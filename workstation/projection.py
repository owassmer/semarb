"""Read a complete, paired desk export. No pricing, funding or admission decisions here."""

from __future__ import annotations

import hashlib
import json
from collections import Counter
from typing import Any

Row = dict[str, Any]


def require(test: bool) -> None:
    if not test:
        raise ValueError("invalid economic export")


def document(items):
    result = dict(items)
    require(len(items) == len(result))
    return result


def pair(line: bytes) -> tuple[Row, Row, str]:
    """--economic-output /dev/stdout writes the full object before ECONOMIC + receipt.

    Use JSON framing, not a split on a string that can occur in a source document.
    Require the full result and its canonical receipt to be for exactly the same inputs.
    """
    require(line.endswith(b"\n"))
    text = line.decode("utf-8")
    decoder = json.JSONDecoder(object_pairs_hook=document)
    full, pos = decoder.raw_decode(text)
    require(text.startswith("ECONOMIC ", pos))
    receipt = decoder.decode(text[pos + len("ECONOMIC ") :])
    source = full.pop("input_identity")
    require(
        receipt.pop("input_encoding")
        == "canonical serde_json ordered-map UTF-8, schema 1"
    )
    raw_digest = receipt.pop("input_sha256")
    require(isinstance(raw_digest, list) and len(raw_digest) == 32)
    digest = bytes(raw_digest)
    encoded = json.dumps(
        source,
        ensure_ascii=False,
        allow_nan=False,
        sort_keys=True,
        separators=(",", ":"),
    )
    require(hashlib.sha256(encoded.encode()).digest() == digest)
    require(
        json.dumps(full, sort_keys=True, allow_nan=False)
        == json.dumps(receipt, sort_keys=True, allow_nan=False)
    )
    require(
        type(source["schema"]) is int
        and type(full["schema"]) is int
        and source["schema"] == full["schema"] == 1
    )
    require(
        type(full["cut"]) is int
        and type(source["cut"]) is int
        and full["cut"] == source["cut"] > 0
    )
    return full, source, digest.hex()


def name_code(x: Row) -> str:
    value = bytes(x["code"])
    try:
        return value.decode("utf-8")
    except UnicodeError:
        return "0x" + value.hex()


def instrument(x: Row) -> Row:
    listing = x["listing"]
    return dict(
        origin=x["origin"],
        registry=bytes(listing["registry"]).hex(),
        code=name_code(listing),
    )


def unpack(table: Row, encoding: str, fields: str):
    columns = fields.split()
    require(table["encoding"] == encoding and table["fields"] == columns)
    entries = table["entries"].splitlines()
    require(len(entries) == table["length"])
    for line in entries:
        yield dict(zip(columns, line.split(","), strict=True))


def indexed(rows, key="id"):
    out = {}
    for row in rows:
        index = int(row[key])
        require(index > 0 and index not in out)
        out[index] = row
    return out


def liquidity(source: Row) -> list[Row]:
    """Expose both route and scarce-resource identity. Never sum displayed sizes."""
    inventory = source["liquidity"]
    require(inventory["encoding"] == "interned_native_liquidity_v2")
    contracts = indexed(inventory["contracts"])
    observations = indexed(inventory["book_observations"])
    provenance = indexed(inventory["route_provenance"])
    volumes = indexed(
        unpack(
            source["resources"],
            "resource_capacity_rational_lines_v1",
            "id source observation capacity",
        )
    )
    limits = indexed(
        unpack(
            source["routes"],
            "route_capacity_rational_lines_v1",
            "id resource_id source observation units capacity",
        )
    )
    routes = indexed(
        unpack(
            inventory["route_bindings"],
            "route_binding_lines_v1",
            "id contract side price resource_id provenance",
        )
    )
    bindings = indexed(
        unpack(
            inventory["resource_bindings"],
            "resource_binding_lines_v1",
            "id contract side price book_observation record_chain",
        )
    )
    require(routes.keys() == limits.keys() and bindings.keys() == volumes.keys())
    candidates = {}
    for candidate in source["books"]:
        for level in unpack(
            candidate["levels"],
            "native_level_rational_lines_v1",
            "route_id price capacity",
        ):
            key = int(level["route_id"])
            require(routes[key]["price"] == level["price"])
            require(
                type(candidate["pool_id"]) is int
                and 0 < candidate["pool_id"] <= len(source["pools"])
            )
            candidates.setdefault(key, []).append(candidate["pool_id"])
    reserves: dict[int, list[str]] = {}
    for hold in source["reserved"]:
        key = hold["route_id"]
        require(key in routes)
        reserves.setdefault(key, []).append(hold["quantity"])
    result = []
    for key, route in routes.items():
        contract = int(route["contract"])
        prov = provenance[int(route["provenance"])]
        rid = int(route["resource_id"])
        binding = bindings[rid]
        require(limits[key]["resource_id"] == route["resource_id"])
        require(
            prov["contract"] == contract
            and int(binding["contract"]) == prov["canonical_contract"]
        )
        obs = observations[prov["authoritative_observation"]]
        require(
            obs["id"] == int(binding["book_observation"])
            and 0 <= obs["cut"] <= source["cut"]
        )
        result.append(
            dict(
                **instrument(contracts[contract]),
                route=str(key),
                resource=str(rid),
                capacity=limits[key]["capacity"],
                resourceCapacity=volumes[rid]["capacity"],
                units=limits[key]["units"],
                side=route["side"],
                price=route["price"],
                mirror=prov["mirror_rule"] is not None,
                observation=str(obs["cut"]),
                pools=candidates.get(key, []),
                reserved=reserves.get(key, []),
            )
        )
    return result


def domain(result: Row) -> Row:
    currency = result["native_currency"]
    growth = result["growth"]
    policy = result["policy"]
    return dict(
        asset=name_code(currency) if currency else None,
        registry=bytes(currency["registry"]).hex() if currency else None,
        admitted=result["admitted"],
        failed=result["failure"] is not None,
        lower=growth["lower"] if growth else None,
        upper=growth["upper"] if growth else None,
        gap=growth["gap"] if growth else None,
        partialFloor=result["partial_fill_floor"],
        lowerRate=policy["lower_rate"] if policy else None,
        upperRate=policy["upper_rate"] if policy else None,
        selected=len(result["selected_orders"]) + len(result["selected_declarations"]),
        reasons=result["admission_reasons"],
    )


def project(line: bytes, balances: bool = False) -> Row:
    """Allowlist display coordinates, never expose native account names, IDs or raw frames."""
    result, source, digest = pair(line)
    require(type(result["admitted"]) is bool)
    timestamp = int(source["evaluation_time"])
    require(timestamp > 0)
    prices = indexed(result["pool_shadow_prices"], "pool_id")
    funding = indexed(result["funding_path"], "pool_id")
    pools = []
    for n, p in enumerate(source["pools"], 1):
        # compile_view assigns pool ids in this order, starting at 1.
        values = {}
        for label, cut in [
            ("total_cash", "attestation_cut"),
            ("available", "available_cut"),
            ("hold", "hold_cut"),
            ("net_liquidation", "net_liquidation_cut"),
        ]:
            observation = p[cut]
            require(observation is None or 0 <= observation <= result["cut"])
            if balances:
                values[label] = {
                    "value": p[label],
                    "observation": str(observation)
                    if observation is not None
                    else None,
                }
        pools.append(
            dict(
                id=n,
                origin=p["origin"],
                asset=name_code(p["asset"]),
                environment=p["capital_environment"],
                conserved=p["conserved"],
                values=values,
                shadow=prices.get(n, {}).get("price"),
                upfront=funding.get(n, {}).get("upfront_gross_reserve"),
            )
        )
    require(all(k <= len(pools) for k in prices.keys() | funding.keys()))
    orders = [
        dict(
            **instrument(o),
            side=o["side"],
            quantity=o["quantity"],
            limit=o["limit_price"],
            debit=o["worst_debit"],
            fee=o["quoted_gross_fee"],
            rebate=o["quoted_rebate"],
            feeBound=o["fee_and_slippage_bound"],
            routes=[str(v["route_id"]) for v in o["route_uses"]],
        )
        for o in result["selected_orders"]
    ]
    # Do not promote a missing position into a zero position. These are the payoff
    # model's inputs, not an assertion of account inventory completeness.
    holdings = []
    for factor in source["support"]:
        authority = [
            instrument(a)
            for a in factor["authority"]
            if "listing" in a and "origin" in a
        ]
        for j, h in enumerate(factor["holdings"]):
            ref = authority[j] if len(authority) == len(factor["holdings"]) else None
            holdings.append(
                dict(
                    contract=ref,
                    asset=name_code(factor["asset"]),
                    quantity=h["quantity"] if balances else None,
                    entitlement=h["cash_entitlement"] if balances else None,
                )
            )
    needs = Counter()
    for row in result["obligations"]:
        info = row["acquisition"]
        detail = info.get("required") if isinstance(info, dict) else None
        needs[
            (row["required"], detail.get("kind") if isinstance(detail, dict) else None)
        ] += 1
    return dict(
        cut=str(result["cut"]),
        digest=digest,
        at=timestamp // 1_000_000,
        admitted=result["admitted"],
        failure=result["failure"] is not None,
        reasons=result["admission_reasons"],
        obligations=[dict(name=k, kind=t, count=n) for (k, t), n in needs.items()],
        reservedComplete=source["reservation_coverage_complete"],
        lossAuthority=source["authorized_loss_room"] is not None,
        domains=[domain(r) for r in result["native_currency_results"] or [result]],
        jointPolicy=result["policy"] is not None,
        conditional=bool(result["native_currency_results"]),
        candidates=len(source["books"]),
        declarations=len(source.get("declared_actions", [])),
        selectedDeclarations=len(result["selected_declarations"]),
        pools=pools,
        holdings=holdings,
        orders=orders,
        levels=liquidity(source),
        balances=balances,
        resourceCount=source["resources"]["length"],
    )
