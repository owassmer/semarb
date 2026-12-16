"""Read-only release measurements from the writer's checksummed custody journal."""
import hashlib
import json
import struct


def custody_records(path):
    # The live writer can be appending. Never pass an incomplete record or
    # scan for byte patterns inside opaque venue payloads.
    with path.open("rb") as journal:
        prior = -1
        while prefix := journal.read(4):
            if len(prefix) < 4:
                return
            size = int.from_bytes(prefix, "little")
            if not 25 <= size <= 64 * 1024 * 1024:  # tape::record::MAX_ENVELOPE_BYTES
                raise ValueError("invalid custody envelope size")
            body = journal.read(size)
            digest = journal.read(32)
            if len(digest) < 32:
                return
            if hashlib.sha256(prefix + body).digest() != digest:
                raise ValueError("custody checksum mismatch")
            seq, _, stamp, tag = struct.unpack_from("<QQQB", body)
            if seq <= prior:
                raise ValueError("custody sequence regressed")
            prior = seq
            yield seq, stamp, tag, body[25:]


def fields(data, offset, count):
    values = []
    for _ in range(count):
        length, = struct.unpack_from("<I", data, offset)
        offset += 4
        end = offset + length
        if end > len(data):
            raise ValueError("short custody field")
        values.append(data[offset:end])
        offset = end
    return values, offset


def execution(path, decisions, *, preparations=None, activated=None):
    """Bind each sampled decision to its receipt, and each write to a preceding intent."""
    intents = {}
    writes = []
    stamps = {}
    run = None
    epoch = None
    if preparations is None:
        preparations = {}
    if activated is None:
        activated = {}
    for seq, stamp, tag, data in custody_records(path):
        if tag == 1:  # Began
            epoch = seq
            run, = struct.unpack_from("<Q", data)
        elif tag == 8 and seq in decisions:  # EconomicDecision
            cut, schema, size = struct.unpack_from("<QHI", data)
            expected = decisions[seq]
            market = expected["evidence"]["market"]
            if (run != market["run"] or cut != expected["cut"] or schema != 1
                    or size != len(data) - 14 or json.loads(data[14:]) != expected
                    or stamp < market["monotonic_ns"]):
                raise ValueError(f"decision differs from custody receipt {seq}")
            stamps[seq] = stamp
        elif tag == 3:  # OrderIntent
            values, offset = fields(data, 0, 6)
            deadline, = struct.unpack_from("<Q", data, offset)
            identity = tuple(value.decode() for value in values[:3])
            intents[seq] = (run, identity, stamp, deadline)
        elif tag == 2:  # Frame
            (origin, channel, account), offset = fields(data, 8, 3)
            if (origin, channel) == (b"capture", b"order/verifier") and preparations:
                # Kind 1 is the verifier declaration. Kind 2 is the durable
                # GrantReady receipt shared by custody and the submitter.
                direction, kind = struct.unpack_from("<BH", data, offset)
                if kind == 1:
                    continue
                (payload,), end = fields(data, offset + 3, 1)
                if (data[:8] != bytes(8) or account or direction or kind != 2 or end != len(data)):
                    raise ValueError("invalid custody activation frame")
                ack = json.loads(payload)
                source = ack["seq"]
                if source in preparations:
                    expected, finished, published = preparations[source]
                    owner = ack["binding"]["owner"]
                    if (ack != expected or (owner["epoch"], owner["run"]) != (epoch, run)
                            or source not in stamps or source in activated or ack["through"] > seq
                            or stamp < stamps[source] or (finished is not None and stamp < finished)
                            or (published is not None and published < stamp)):
                        raise ValueError("custody activation differs from preparation")
                    activated[source] = stamp
                continue
            if (origin, channel) != (b"capture", b"order/transport"):
                continue
            (payload,), end = fields(data, offset + 3, 1)
            receipt = json.loads(payload)
            if (data[:8] != bytes(8) or data[offset:offset + 3] != b"\x00\x01\x00"
                    or end != len(data) or receipt["schema"] != 1 or not run):
                raise ValueError("invalid transport receipt")
            intent = receipt["intent_seq"]
            if intent not in intents:
                raise ValueError("missing or reused custody intent")
            began, identity, recorded, deadline = intents.pop(intent)
            order_id = receipt["client_order_id"]
            if (began != run or run != receipt["run_id"] or account.decode() != receipt["account"]
                    or identity != (order_id, receipt["origin"], receipt["account"])):
                raise ValueError("transport identity differs from intent")
            start = receipt["write_start_monotonic_ns"]
            finish = receipt["write_end_monotonic_ns"]
            reply = receipt["response_monotonic_ns"]
            outcome = receipt["write_outcome"]
            if (outcome not in ("flushed", "error") or not recorded <= start <= finish <= stamp
                    or (reply is not None and (outcome != "flushed" or not finish <= reply <= stamp))):
                raise ValueError("inconsistent transport clocks or outcome")
            writes.append(dict(run=run, id=order_id, intent=intent, intent_ns=recorded,
                               write_start_ns=start, write_end_ns=finish, outcome=outcome,
                               response_ns=reply, deadline_ns=deadline))
    if stamps.keys() != decisions.keys():
        raise ValueError("reported decision missing from custody journal")
    if activated.keys() != preparations.keys():
        raise ValueError("reported activation missing from custody journal")
    return stamps, writes


def attach_execution(report, path, decisions, preparations):
    activated = {}
    stamps, writes = execution(path, decisions, preparations=preparations, activated=activated)
    reads = {}
    for cut in report["cuts"]:
        recorded = stamps[cut["receipt"]]
        read = decisions[cut["receipt"]]["evidence"]["market"]["monotonic_ns"]
        elapsed = recorded - read
        if "read_to_recording_ns" in cut:
            begin = cut["read_to_recording_ns"]
            if not begin <= elapsed <= begin + cut["recording_ns"]:
                raise ValueError("custody timestamp outside decision recording")
        cut["read_to_custody_ns"] = elapsed
        if cut["receipt"] not in activated:
            continue
        approval = activated[cut["receipt"]]
        cut["read_to_activation_ns"] = approval - read
        if any(read + call["read_to_submission_ns"] < approval for call in cut.get("direct_submissions", [])):
            raise ValueError("submission predates custody activation")
        for grant in cut["authorizations"]:
            grant["window_at_custody_ns"] = grant["window_at_read_ns"] - elapsed
            grant["window_at_activation_ns"] = grant["window_at_read_ns"] - (approval - read)
            reads[grant["id"]] = (cut["run"], read, approval)
    inputs = {}
    for reaction in report["conditional_submissions"]:
        if reaction["id"] in inputs:
            raise ValueError("ambiguous conditional trigger")
        inputs[reaction["id"]] = reaction["newest_input_ns"]
    matched = []
    samples = []
    for write in writes:
        order_id = write["id"]
        if order_id not in reads:
            continue
        run, read, recorded = reads[order_id]
        if write["run"] != run or write["intent_ns"] < recorded:
            raise ValueError("write predates its authorization")
        write["read_to_write_start_ns"] = write["write_start_ns"] - read
        if write["deadline_ns"]:
            write["window_at_write_ns"] = write["deadline_ns"] - write["write_start_ns"]
        if write["outcome"] == "flushed":
            write["read_to_flush_ns"] = write["write_end_ns"] - read
            if order_id in inputs:
                if not 0 < inputs[order_id] <= write["write_start_ns"]:
                    raise ValueError("write predates its triggering evidence")
                latency = write["write_end_ns"] - inputs[order_id]
                write["input_to_flush_ns"] = latency
                samples.append(latency)
        matched.append(write)
    report["transport_receipts"] = matched
    report["flushed_orders"] = sum(write["outcome"] == "flushed" for write in matched)
    report["unattributed_transport_receipts"] = len(writes) - len(matched)
    report["conditional_flushes"] = len(samples)
    report["conditional_input_to_flush_p999_ns"] = (
        sorted(samples)[(999 * len(samples) - 1) // 1000] if samples else None)
