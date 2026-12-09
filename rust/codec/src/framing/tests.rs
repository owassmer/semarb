//! Each transport's units read frame by frame, as `wire` writes them; and a stream whose channel
//! the catalog does not describe in both directions refused at set-up, by name.

use super::{Read, SetUp, Stream};
use crate::catalog_sources::GRAMMAR_CME_FTP;
use crate::primary_sources::{GRAMMAR_NTP_V4, GRAMMAR_SEC_EDGAR};
use crate::rows_description::LoadedCatalog;
use crate::transport::{
    self, BacklogInterval, BodyEnd, Endpoints, Instant, PartialUnit, TransferEnd,
};
use crate::tree::Node;
use crate::Refusal;

/// A tree written out, so a test can hold it whole.
fn written(node: &Node) -> String {
    match node {
        Node::Object { members } => {
            let inner: Vec<String> = members
                .iter()
                .map(|m| {
                    format!(
                        "{}:{}",
                        String::from_utf8_lossy(m.key.bytes()),
                        written(&m.value)
                    )
                })
                .collect();
            format!("{{{}}}", inner.join(","))
        }
        Node::Array { items } => {
            let inner: Vec<String> = items.iter().map(written).collect();
            format!("[{}]", inner.join(","))
        }
        Node::Text { bytes } => format!("{:?}", String::from_utf8_lossy(bytes.bytes())),
        Node::Number { bytes } => String::from_utf8_lossy(bytes.bytes()).into_owned(),
        Node::Flag { value } => value.to_string(),
        Node::Null => "null".to_owned(),
    }
}

fn whole(read: Read) -> Result<String, Refusal> {
    match read {
        Read::Whole { tree, .. } => tree.map(|node| written(&node)),
        Read::Part => panic!("a part, not a whole unit"),
        Read::Transport { .. } => panic!("a transport's frame, not a whole unit"),
        Read::Malformed { .. } => panic!("a fault, not a whole unit"),
    }
}

fn own(read: Read) -> Result<String, Refusal> {
    match read {
        Read::Transport { tree } => tree.map(|node| written(&node)),
        Read::Part => panic!("a part, not the transport's own frame"),
        Read::Whole { .. } => panic!("a whole unit, not the transport's own frame"),
        Read::Malformed { .. } => panic!("a fault, not the transport's own frame"),
    }
}

fn refused(result: Result<Stream, SetUp>) -> SetUp {
    match result {
        Ok(_) => panic!("the stream was set up"),
        Err(set_up) => set_up,
    }
}

fn part(read: Read) {
    match read {
        Read::Part => {}
        Read::Whole { .. } | Read::Transport { .. } | Read::Malformed { .. } => {
            panic!("not a part")
        }
    }
}

/// The key a whole unit carries, its tree read.
fn credential(read: Read) -> Option<String> {
    match read {
        Read::Whole { tree, credential } => {
            tree.expect("the unit is read");
            credential.map(|key| String::from_utf8_lossy(key.bytes()).into_owned())
        }
        Read::Part => panic!("a part, not a whole unit"),
        Read::Transport { .. } => panic!("a transport's frame, not a whole unit"),
        Read::Malformed { .. } => panic!("a fault, not a whole unit"),
    }
}

/// A marker on the tape naming the key a credential was made with.
fn signed_marker(key: u8) -> String {
    crate::marker::Marker {
        scheme: "PMUS-ED25519".to_owned(),
        version: "v1".to_owned(),
        reusable: false,
        wire_len: 88,
        spki_sha256: Some([key; 32]),
    }
    .text()
}

/// A request's head holding these values, each under a field name of its own.
fn head_with(values: &[String]) -> String {
    let mut head = "GET /x HTTP/1.1\r\nHost: x\r\n".to_owned();
    for (at, value) in values.iter().enumerate() {
        head.push_str(&format!("X-Credential-{at}: {value}\r\n"));
    }
    head.push_str("\r\n");
    head
}

/// An HTTP request, and the exchange its response completes, carry the key the request was signed
/// with, as the marker in its head names it. The controls: a head whose only marker is a secret's
/// names no key, nor does one whose value only begins like a marker; and a head whose markers
/// name two keys is no one key's, so the request and its exchange are refused, never read as
/// ones that went under no key.
#[test]
fn an_exchange_carries_the_key_its_request_was_signed_with() {
    use transport::http1::*;
    let carried = |head: String| -> (Option<String>, Option<String>) {
        let mut stream =
            Stream::in_grammars(TRANSPORT, GRAMMAR_SEC_EDGAR, GRAMMAR_SEC_EDGAR).unwrap();
        part(stream.sent(1, REQUEST_PART, head.as_bytes()));
        let request = credential(stream.sent(2, REQUEST_END, b""));
        part(stream.received(
            RESPONSE_HEAD_PART,
            b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\n",
        ));
        part(stream.received(RESPONSE_HEAD_END, b""));
        part(stream.received(BODY_PART, b"{}"));
        let exchange = credential(stream.received(BODY_END, &BodyEnd::StatedLength(2).encode()));
        (request, exchange)
    };
    let secret = crate::marker::Marker {
        scheme: "PMUS-KEY-ID".to_owned(),
        version: "v1".to_owned(),
        reusable: true,
        wire_len: 36,
        spki_sha256: None,
    }
    .text();
    let key = Some("ab".repeat(32));
    assert_eq!(
        carried(head_with(&[secret.clone(), signed_marker(0xab)])),
        (key.clone(), key)
    );
    assert_eq!(carried(head_with(&[secret])), (None, None));
    assert_eq!(
        carried(head_with(&[format!("{}x", signed_marker(0xab))])),
        (None, None)
    );
    let mut stream = Stream::in_grammars(TRANSPORT, GRAMMAR_SEC_EDGAR, GRAMMAR_SEC_EDGAR).unwrap();
    let two = head_with(&[signed_marker(0xab), signed_marker(0xcd)]);
    part(stream.sent(1, REQUEST_PART, two.as_bytes()));
    assert!(matches!(
        whole(stream.sent(2, REQUEST_END, b"")),
        Err(Refusal::BadFraming {
            part: "credential_markers",
            ..
        })
    ));
    part(stream.received(
        RESPONSE_HEAD_PART,
        b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\n",
    ));
    part(stream.received(RESPONSE_HEAD_END, b""));
    part(stream.received(BODY_PART, b"{}"));
    assert!(whole(stream.received(BODY_END, &BodyEnd::StatedLength(2).encode())).is_err());
}

/// A stream that authenticates at its opening carries the key of its upgrade request in every
/// message, received and sent; a stream whose opening names no key carries none.
#[test]
fn a_stream_s_messages_carry_the_key_its_opening_was_signed_with() {
    use transport::ws::*;
    for (head, key) in [
        (head_with(&[signed_marker(0xab)]), Some("ab".repeat(32))),
        (head_with(&[]), None),
    ] {
        let mut stream =
            Stream::in_grammars(TRANSPORT, GRAMMAR_SEC_EDGAR, GRAMMAR_SEC_EDGAR).unwrap();
        own(stream.sent(1, UPGRADE_REQUEST, head.as_bytes())).expect("the opening");
        part(stream.received(MESSAGE_PART, b"{\"type\":\"ok\"}"));
        assert_eq!(
            credential(stream.received(MESSAGE_END, &[OPCODE_TEXT])),
            key
        );
        part(stream.sent(2, MESSAGE_PART, b"{\"cmd\":\"subscribe\"}"));
        assert_eq!(credential(stream.sent(3, MESSAGE_END, &[OPCODE_TEXT])), key);
    }
}

/// A stream whose opening names no one key (an upgrade request that is no request head, or whose
/// markers name two keys) has every message refused, received and sent, never read as messages
/// that went under no key: the key they went under is unknown. The opening itself is refused.
#[test]
fn a_stream_whose_opening_names_no_one_key_has_its_messages_refused() {
    use transport::ws::*;
    for opening in [
        b"GET /x HTTP/1.1\r\nHost x\r\n\r\n".to_vec(),
        head_with(&[signed_marker(0xab), signed_marker(0xcd)]).into_bytes(),
    ] {
        let mut stream =
            Stream::in_grammars(TRANSPORT, GRAMMAR_SEC_EDGAR, GRAMMAR_SEC_EDGAR).unwrap();
        assert!(own(stream.sent(1, UPGRADE_REQUEST, &opening)).is_err());
        part(stream.received(MESSAGE_PART, b"{\"type\":\"ok\"}"));
        assert!(matches!(
            whole(stream.received(MESSAGE_END, &[OPCODE_TEXT])),
            Err(Refusal::BadFraming {
                part: "ws_upgrade_request",
                ..
            })
        ));
        part(stream.sent(2, MESSAGE_PART, b"{\"cmd\":\"subscribe\"}"));
        assert!(matches!(
            whole(stream.sent(3, MESSAGE_END, &[OPCODE_TEXT])),
            Err(Refusal::BadFraming {
                part: "ws_upgrade_request",
                ..
            })
        ));
    }
}

/// A request the desk sent is the act's tree, keyed by its first part's record; the response
/// that answers it is the exchange's tree, its body decoded and read in the channel's grammar.
#[test]
fn an_http_request_is_an_act_and_its_response_completes_the_exchange() {
    use transport::http1::*;
    let mut stream = Stream::in_grammars(TRANSPORT, GRAMMAR_SEC_EDGAR, GRAMMAR_SEC_EDGAR).unwrap();
    let addresses = Endpoints {
        local: "a".to_owned(),
        peer: "b".to_owned(),
    };
    assert_eq!(
        own(stream.received(ADDRESSES, &addresses.encode())),
        Ok("{local:\"a\",peer:\"b\"}".to_owned())
    );
    part(stream.sent(7, REQUEST_PART, b"GET /v2/mark"));
    part(stream.sent(
        8,
        REQUEST_PART,
        b"ets?status=open HTTP/1.1\r\nHost: x\r\n\r\n",
    ));
    assert_eq!(
        whole(stream.sent(9, REQUEST_END, b"")),
        Ok(
            "{record:7,method:\"GET\",path:[\"v2\",\"markets\"],query:{status:[\"open\"]}}"
                .to_owned()
        )
    );
    part(stream.received(RESPONSE_HEAD_PART, b"HTTP/1.1 200 OK\r\n"));
    part(stream.received(RESPONSE_HEAD_PART, b"Content-Length: 14\r\n\r\n"));
    part(stream.received(RESPONSE_HEAD_END, b""));
    part(stream.received(BODY_PART, b"{\"markets\""));
    part(stream.received(BODY_PART, b":[]}"));
    assert_eq!(
        whole(stream.received(BODY_END, &BodyEnd::StatedLength(14).encode())),
        Ok("{request:{record:7,method:\"GET\",path:[\"v2\",\"markets\"],query:{status:[\"open\"]}},\
            status:200,headers:{content-length:\"14\"},body:{markets:[]}}"
            .to_owned())
    );
    // A response with no request before it answers nothing.
    part(stream.received(
        RESPONSE_HEAD_PART,
        b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n",
    ));
    part(stream.received(RESPONSE_HEAD_END, b""));
    assert!(matches!(
        whole(stream.received(BODY_END, &BodyEnd::StatedLength(0).encode())),
        Err(Refusal::MissingField { field: "request" })
    ));
}

/// An interim (1xx) response is the transport's own, a head alone, and the final response that
/// follows it completes the exchange with the request both answer.
#[test]
fn an_interim_response_leaves_the_exchange_to_the_final_one() {
    use transport::http1::*;
    let mut stream = Stream::in_grammars(TRANSPORT, GRAMMAR_SEC_EDGAR, GRAMMAR_SEC_EDGAR).unwrap();
    part(stream.sent(4, REQUEST_PART, b"GET /a HTTP/1.1\r\nHost: x\r\n\r\n"));
    whole(stream.sent(5, REQUEST_END, b"")).unwrap();
    part(stream.received(
        RESPONSE_HEAD_PART,
        b"HTTP/1.1 103 Early Hints\r\nLink: </s>\r\n\r\n",
    ));
    assert_eq!(
        own(stream.received(RESPONSE_HEAD_END, b"")),
        Ok("{status:103,headers:{link:\"</s>\"},body:null}".to_owned())
    );
    part(stream.received(
        RESPONSE_HEAD_PART,
        b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\n",
    ));
    part(stream.received(RESPONSE_HEAD_END, b""));
    part(stream.received(BODY_PART, b"{}"));
    assert_eq!(
        whole(stream.received(BODY_END, &BodyEnd::StatedLength(2).encode())),
        Ok(
            "{request:{record:4,method:\"GET\",path:[\"a\"],query:{}},status:200,\
            headers:{content-length:\"2\"},body:{}}"
                .to_owned()
        )
    );
    // A 101 is no interim response: it is held as the response, and a body's end after it is
    // read against it.
    part(stream.sent(6, REQUEST_PART, b"GET /b HTTP/1.1\r\nHost: x\r\n\r\n"));
    whole(stream.sent(7, REQUEST_END, b"")).unwrap();
    part(stream.received(
        RESPONSE_HEAD_PART,
        b"HTTP/1.1 101 Switching Protocols\r\n\r\n",
    ));
    part(stream.received(RESPONSE_HEAD_END, b""));
}

/// The body's end states how many bytes the body held; parts that disagree are not of the
/// transport's grammar, and a body in gzip is decoded as its head says.
#[test]
fn an_http_body_is_held_to_its_end_and_decoded_by_its_coding() {
    use transport::http1::*;
    let mut stream = Stream::in_grammars(TRANSPORT, GRAMMAR_SEC_EDGAR, GRAMMAR_SEC_EDGAR).unwrap();
    let ask = |stream: &mut Stream, record: u64| {
        part(stream.sent(record, REQUEST_PART, b"GET / HTTP/1.1\r\nHost: x\r\n\r\n"));
        whole(stream.sent(record + 1, REQUEST_END, b"")).unwrap();
    };
    ask(&mut stream, 1);
    part(stream.received(
        RESPONSE_HEAD_PART,
        b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\n",
    ));
    part(stream.received(RESPONSE_HEAD_END, b""));
    part(stream.received(BODY_PART, b"{}"));
    assert!(matches!(
        whole(stream.received(BODY_END, &BodyEnd::StatedLength(3).encode())),
        Err(Refusal::BadFraming {
            part: "http_body_end",
            ..
        })
    ));
    // `{}` in a stored gzip member.
    let payload = b"{}";
    let mut gzip = vec![0x1f, 0x8b, 8, 0, 0, 0, 0, 0, 0, 3, 1, 2, 0, 0xfd, 0xff];
    gzip.extend_from_slice(payload);
    gzip.extend_from_slice(&crate::gzip::crc32(payload).to_le_bytes());
    gzip.extend_from_slice(&2u32.to_le_bytes());
    ask(&mut stream, 3);
    part(stream.received(
        RESPONSE_HEAD_PART,
        b"HTTP/1.1 200 OK\r\nContent-Encoding: gzip\r\nTransfer-Encoding: chunked\r\n\r\n",
    ));
    part(stream.received(RESPONSE_HEAD_END, b""));
    part(stream.received(BODY_PART, &gzip));
    let total = u64::try_from(gzip.len()).unwrap();
    assert_eq!(
        whole(
            stream.received(
                BODY_END,
                &BodyEnd::FinalChunk {
                    total_bytes: total,
                    trailers: Vec::new(),
                }
                .encode(),
            )
        ),
        Ok(
            "{request:{record:3,method:\"GET\",path:[],query:{}},status:200,\
            headers:{content-encoding:\"gzip\",transfer-encoding:\"chunked\"},body:{}}"
                .to_owned()
        )
    );
    // A fault the transport observed ends the exchange in progress.
    ask(&mut stream, 5);
    let fault = PartialUnit {
        reason: "eof".to_owned(),
        observed: b"HTTP/1.1 2".to_vec(),
    };
    assert!(matches!(
        stream.received(PARTIAL_OR_MALFORMED, &fault.encode()),
        Read::Malformed { tree: Ok(_) }
    ));
}

/// A message is whole at its end, which states its opcode; the transport's own frames
/// between its parts are read as they come and leave it whole.
#[test]
fn a_websocket_message_is_whole_at_its_end() {
    use transport::ws::*;
    let mut stream = Stream::in_grammars(TRANSPORT, GRAMMAR_SEC_EDGAR, GRAMMAR_SEC_EDGAR).unwrap();
    part(stream.received(
        UPGRADE_RESPONSE_PART,
        b"HTTP/1.1 101 Switching Protocols\r\n",
    ));
    part(stream.received(UPGRADE_RESPONSE_PART, b"Upgrade: websocket\r\n\r\n"));
    assert_eq!(
        own(stream.received(UPGRADE_RESPONSE_END, b"")),
        Ok("{status:101,headers:{upgrade:\"websocket\"},body:null}".to_owned())
    );
    part(stream.received(MESSAGE_PART, b"{\"type\":"));
    assert_eq!(
        own(stream.received(PING, b"p")),
        Ok("{ping:\"p\"}".to_owned())
    );
    part(stream.received(MESSAGE_PART, b"\"ok\"}"));
    assert_eq!(
        whole(stream.received(MESSAGE_END, &[OPCODE_TEXT])),
        Ok("{type:\"ok\"}".to_owned())
    );
    // An empty message is whole too, and read by its grammar.
    assert!(whole(stream.received(MESSAGE_END, &[OPCODE_TEXT])).is_err());
    assert!(matches!(
        whole(stream.received(MESSAGE_END, &[3])),
        Err(Refusal::BadFraming {
            part: "ws_message_end",
            ..
        })
    ));
    // A subscription the desk sent is an act, read in the sent grammar.
    part(stream.sent(40, MESSAGE_PART, b"{\"cmd\":\"subscribe\"}"));
    assert_eq!(
        whole(stream.sent(41, MESSAGE_END, &[OPCODE_TEXT])),
        Ok("{cmd:\"subscribe\"}".to_owned())
    );
    let interval = BacklogInterval {
        from: Instant {
            wall_ns: 1,
            monotonic_ns: 2,
        },
        to: Instant {
            wall_ns: 3,
            monotonic_ns: 4,
        },
        reads_with_pending: 5,
        max_pending_bytes: 6,
    };
    assert!(own(stream.received(BACKLOG, &interval.encode())).is_ok());
    assert!(matches!(
        own(stream.received(99, b"")),
        Err(Refusal::UnknownVariant {
            field: "frame_kind",
            ..
        })
    ));
}

/// The first unit a TWS session receives is the server's reply to the opening, by its place;
/// every later one is read in the channel's grammar.
#[test]
fn the_first_tws_unit_received_is_the_reply_to_the_opening() {
    use transport::tws::*;
    let mut stream =
        Stream::in_grammars(TRANSPORT, crate::ibkr_tws::GRAMMAR, GRAMMAR_SEC_EDGAR).unwrap();
    assert!(own(stream.sent(1, CLIENT_OPENING, b"API\0\0\0\0\x09v226..228")).is_ok());
    part(stream.received(UNIT_PART, b"228\x00"));
    part(stream.received(UNIT_PART, b"20261208 01:01:01 EST\x00"));
    assert_eq!(
        whole(stream.received(UNIT_END, b"")),
        Ok(
            "{handshake:true,serverVersion:228,connectionTime:\"20261208 01:01:01 EST\"}"
                .to_owned()
        )
    );
    // The same bytes later in the session are no reply to the opening: a unit like any other,
    // in the channel's grammar, which has no unit of this form.
    part(stream.received(UNIT_PART, b"228\x0020261208 01:01:01 EST\x00"));
    assert!(whole(stream.received(UNIT_END, b"")).is_err());
    assert!(own(stream.sent(2, SESSION_UNIT, b"\0\0\0\x47")).is_ok());
    part(stream.sent(3, UNIT_PART, b"{\"req\":"));
    part(stream.sent(4, UNIT_PART, b"2}"));
    assert_eq!(
        whole(stream.sent(5, UNIT_END, b"")),
        Ok("{req:2}".to_owned())
    );
}

/// An FTP transfer is read with the command that opened it, on the same stream as the
/// session's control connection; a transfer the control connection did not complete holds no
/// whole content.
#[test]
fn an_ftp_transfer_is_read_with_its_command() {
    use transport::ftp::*;
    let mut stream = Stream::in_grammars(TRANSPORT, GRAMMAR_CME_FTP, GRAMMAR_CME_FTP).unwrap();
    assert!(own(stream.sent(1, CONTROL_SENT, b"PASV\r\n")).is_ok());
    assert!(own(stream.received(CONTROL_RECEIVED_PART, b"227 Entering Passive Mode")).is_ok());
    part(stream.sent(
        2,
        TRANSFER_COMMAND_PART,
        b"RETR /fprf/csv/CME.EventContracts.20261208.csv\r\n",
    ));
    assert_eq!(
        whole(stream.sent(3, TRANSFER_COMMAND_END, b"")),
        Ok("{verb:\"RETR\",argument:\"/fprf/csv/CME.EventContracts.20261208.csv\"}".to_owned())
    );
    part(stream.received(DATA_PART, b"Exch,PFCode\r\n"));
    part(stream.received(DATA_PART, b"CME,EC\r\n"));
    let end = TransferEnd::Completed {
        total_bytes: 21,
        reply_code: 226,
    };
    assert_eq!(
        whole(stream.received(DATA_END, &end.encode())),
        Ok(
            "{command:{verb:\"RETR\",argument:\"/fprf/csv/CME.EventContracts.20261208.csv\"},\
            end:{how:\"completed\",totalBytes:21,replyCode:226},\
            content:{headers:[\"Exch\",\"PFCode\"],rows:[{Exch:\"CME\",PFCode:\"EC\"}]}}"
                .to_owned()
        )
    );
    // The same bytes, opened by NLST, are a listing.
    part(stream.sent(4, TRANSFER_COMMAND_PART, b"NLST /fprf/csv\r\n"));
    whole(stream.sent(5, TRANSFER_COMMAND_END, b"")).unwrap();
    part(stream.received(DATA_PART, b"a.csv\r\nb.csv\r\n"));
    assert_eq!(
        whole(
            stream.received(
                DATA_END,
                &TransferEnd::Completed {
                    total_bytes: 14,
                    reply_code: 226,
                }
                .encode(),
            )
        ),
        Ok("{command:{verb:\"NLST\",argument:\"/fprf/csv\"},\
            end:{how:\"completed\",totalBytes:14,replyCode:226},\
            content:{entries:[\"a.csv\",\"b.csv\"]}}"
            .to_owned())
    );
    // A transfer that did not complete is not whole.
    part(stream.sent(6, TRANSFER_COMMAND_PART, b"NLST /fprf/csv\r\n"));
    whole(stream.sent(7, TRANSFER_COMMAND_END, b"")).unwrap();
    part(stream.received(DATA_PART, b"a.csv\r\n"));
    let cut = TransferEnd::NotCompleted {
        total_bytes: 7,
        reply_code: 426,
    };
    assert!(matches!(
        whole(stream.received(DATA_END, &cut.encode())),
        Err(Refusal::BadFraming {
            part: "ftp_transfer",
            ..
        })
    ));
    // Data with no command before it is no transfer.
    part(stream.received(DATA_PART, b"x"));
    assert!(matches!(
        whole(
            stream.received(
                DATA_END,
                &TransferEnd::Completed {
                    total_bytes: 1,
                    reply_code: 226
                }
                .encode()
            )
        ),
        Err(Refusal::MissingField {
            field: "ftp_transfer_command"
        })
    ));
}

/// An NTP datagram is whole by its transport; the client's is an act, whole at its end.
#[test]
fn an_ntp_datagram_is_whole() {
    use transport::ntp::*;
    let mut stream = Stream::in_grammars(TRANSPORT, GRAMMAR_NTP_V4, GRAMMAR_NTP_V4).unwrap();
    let mut datagram = [0u8; 48];
    datagram[0] = 0x23;
    part(stream.sent(1, CLIENT_DATAGRAM, &datagram));
    assert!(whole(stream.sent(2, CLIENT_DATAGRAM_END, b"")).is_ok());
    datagram[0] = 0x24;
    datagram[1] = 2;
    assert!(whole(stream.received(SERVER_DATAGRAM, &datagram)).is_ok());
    assert!(whole(stream.received(SERVER_DATAGRAM, &datagram[..47])).is_err());
}

/// A stream is set up where the catalog describes its channel in both directions over a
/// transport that carries its units, and refused at set-up, by name, otherwise: a transport that
/// is none of the transports; a channel whose units are HTTP exchanges over a transport that
/// carries none; a channel with no description of what the desk sends on it; and a channel with
/// none of what the origin sends. The control for the sent flow is the compiled catalog with
/// that one channel's sent description moved to another name, every row still reached.
#[test]
fn a_stream_without_both_readers_is_refused_at_set_up() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../rows/compiled/pure.json");
    let bytes = std::fs::read(path).unwrap();
    let catalog = LoadedCatalog::from_json_bytes(&bytes).unwrap();
    assert_eq!(
        refused(Stream::of(&catalog, "o", "c", "carrier pigeon")),
        SetUp::Transport {
            transport: "carrier pigeon".to_owned()
        }
    );
    let channel = catalog
        .channels
        .iter()
        .find(|meta| meta.flow_kind == "received" && meta.http_exchange)
        .expect("the catalog describes an HTTP channel");
    let origin = channel
        .origin
        .clone()
        .expect("a received flow names its origin");
    let name = channel.channel.clone();
    assert!(
        Stream::of(&catalog, &origin, &name, transport::http1::TRANSPORT).is_ok(),
        "{origin} | {name} is described in both directions"
    );
    assert_eq!(
        refused(Stream::of(
            &catalog,
            &origin,
            &name,
            transport::ws::TRANSPORT
        )),
        SetUp::Exchange {
            origin: origin.clone(),
            channel: name.clone(),
            transport: transport::ws::TRANSPORT.to_owned()
        }
    );
    let mut document: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    let mut moved = 0;
    for described in document["channels"].as_array_mut().unwrap() {
        let flow = &mut described["flow"];
        if flow["kind"] == "sent"
            && flow["origin"] == origin.as_str()
            && flow["channel"] == name.as_str()
        {
            flow["channel"] = serde_json::Value::from(format!("{name}, under another name"));
            moved += 1;
        }
    }
    assert_eq!(moved, 1, "the channel has one sent description");
    let without = LoadedCatalog::from_json_bytes(&serde_json::to_vec(&document).unwrap()).unwrap();
    assert_eq!(
        refused(Stream::of(
            &without,
            &origin,
            &name,
            transport::http1::TRANSPORT
        )),
        SetUp::Sent {
            origin: origin.clone(),
            channel: name.clone()
        }
    );
    assert_eq!(
        refused(Stream::of(
            &catalog,
            &origin,
            "no such channel",
            transport::http1::TRANSPORT
        )),
        SetUp::Received {
            origin,
            channel: "no such channel".to_owned()
        }
    );
}
