//! What a frame on a stream is.
//!
//! A stream's frames are read by one [`Stream`], made when the stream opens, from the catalog
//! and the stream's transport. Every frame is one of four things:
//!
//! - a part of a unit, whose unit is whole at its end ([`Read::Part`]);
//! - a whole unit, read by its channel's description in its direction: what the origin sends,
//!   or the act the desk sends ([`Read::Whole`]);
//! - one of the transport's own frames: the connection's addresses, the peer's verification, a
//!   backlog of reads, a session's own exchange ([`Read::Transport`]);
//! - the transport's record of a fault it observed, at the extent it observed
//!   ([`Read::Malformed`]).
//!
//! A whole unit is its tree, or how it is not of its grammar; a transport's frame is its tree in
//! the transport's grammar, or how it is not of it. There is no third answer, and no frame
//! without its reader: a stream whose channel the catalog does not describe in both directions,
//! or whose transport is not one of [`crate::transport`]'s, is refused at set-up by name, and
//! none of its frames is read.
//!
//! What a frame is to its transport is said by the transport alone: its name, the frame's
//! direction and the frame's kind. Nothing here looks into a frame's bytes to decide what it is.
//! An HTTP exchange is the request the desk sent and the response that answered it, keyed by the
//! request's record; an FTP transfer is read with the command that opened it; the first unit a
//! TWS session receives is the server's reply to the opening, by its place, read by its
//! grammar's reader of that reply.
//!
//! A whole unit carries the key that authenticated it, where its stream names one: the public
//! identity a credential's marker on the tape states ([`crate::marker`]). An HTTP exchange's is
//! its request's, from the request's head; a WebSocket's messages carry their opening's, from the
//! upgrade request. A head whose markers name no key, or two, names none.

use std::fmt;

use crate::http1;
use crate::marker::Marker;
use crate::rows_description::LoadedCatalog;
use crate::transport::{
    self, form_node, BacklogInterval, BodyEnd, Endpoints, PartialUnit, PeerVerification,
    TransferEnd,
};
use crate::tree::{member, node_text, Node, Text};
use crate::Refusal;

/// Why a stream has no reader: it is refused at set-up, by name.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SetUp {
    /// The stream's transport is none of [`crate::transport`]'s.
    Transport { transport: String },
    /// The catalog does not describe what the origin sends on the channel.
    Received { origin: String, channel: String },
    /// The catalog does not describe what the desk sends the origin on the channel: its acts.
    Sent { origin: String, channel: String },
    /// The channel's description reads HTTP exchanges and its transport carries none, or the
    /// transport carries them and the description does not read them.
    Exchange {
        origin: String,
        channel: String,
        transport: String,
    },
}

impl fmt::Display for SetUp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SetUp::Transport { transport } => {
                write!(f, "no transport of this name: {transport:?}")
            }
            SetUp::Received { origin, channel } => write!(
                f,
                "the catalog does not describe what {origin} sends on {channel}"
            ),
            SetUp::Sent { origin, channel } => write!(
                f,
                "the catalog does not describe what the desk sends {origin} on {channel}"
            ),
            SetUp::Exchange {
                origin,
                channel,
                transport,
            } => write!(
                f,
                "{origin} {channel}: its description and its transport {transport:?} differ on \
                 whether its units are HTTP exchanges"
            ),
        }
    }
}

impl std::error::Error for SetUp {}

/// What a frame is.
pub enum Read {
    /// A unit is whole: its tree in the grammar of its channel and its direction, or how it is
    /// not of that grammar; and the key that authenticated it, where its stream names one.
    Whole {
        tree: Result<Node, Refusal>,
        credential: Option<Text>,
    },
    /// A part of a unit. The unit is whole at its end.
    Part,
    /// One of the transport's own frames: its tree in the transport's grammar, or how it is not
    /// of it.
    Transport { tree: Result<Node, Refusal> },
    /// The transport's record of a fault it observed, at the extent it observed: its tree, or
    /// how it is not of the transport's grammar. A unit in progress ends with it.
    Malformed { tree: Result<Node, Refusal> },
}

/// The reader of one stream's frames, in the order the stream has them.
pub struct Stream {
    /// The grammar of what the origin sends.
    received: crate::Grammar,
    /// The grammar of what the desk sends: its acts.
    sent: crate::Grammar,
    state: State,
}

enum State {
    Http1(Http1),
    Ws(Ws),
    Tws(Tws),
    Ftp(Ftp),
    Ntp(Ntp),
}

impl Stream {
    /// The reader of a stream that opened to an origin, on a channel, over a transport, under
    /// this catalog: refused, by name, where the catalog does not describe the channel in both
    /// directions or the transport is none of [`crate::transport`]'s.
    pub fn of(
        catalog: &LoadedCatalog,
        origin: &str,
        channel: &str,
        transport: &str,
    ) -> Result<Stream, SetUp> {
        let (state, exchanges) = state_of(transport)?;
        let Some(received) = catalog.received_channel(origin, channel) else {
            return Err(SetUp::Received {
                origin: origin.to_owned(),
                channel: channel.to_owned(),
            });
        };
        let Some(sent) = catalog.sent_channel(origin, channel) else {
            return Err(SetUp::Sent {
                origin: origin.to_owned(),
                channel: channel.to_owned(),
            });
        };
        if received.http_exchange != exchanges {
            return Err(SetUp::Exchange {
                origin: origin.to_owned(),
                channel: channel.to_owned(),
                transport: transport.to_owned(),
            });
        }
        Ok(Stream {
            received: received.grammar.clone(),
            sent: sent.grammar.clone(),
            state,
        })
    }

    /// The reader of a stream over a transport whose units are read in these two grammars.
    #[cfg(test)]
    fn in_grammars(transport: &str, received: &str, sent: &str) -> Result<Stream, SetUp> {
        let (state, _) = state_of(transport)?;
        Ok(Stream {
            received: crate::Grammar::named(received),
            sent: crate::Grammar::named(sent),
            state,
        })
    }

    /// What a frame the stream received is.
    pub fn received(&mut self, kind: u8, bytes: &[u8]) -> Read {
        let grammar = &self.received;
        match &mut self.state {
            State::Http1(http) => http.received(grammar, kind, bytes),
            State::Ws(ws) => ws.received(grammar, kind, bytes),
            State::Tws(tws) => tws.received(grammar, kind, bytes),
            State::Ftp(ftp) => ftp.received(grammar, kind, bytes),
            State::Ntp(_) => ntp_received(grammar, kind, bytes),
        }
    }

    /// What a frame the desk sent on the stream is, at its record.
    pub fn sent(&mut self, record: u64, kind: u8, bytes: &[u8]) -> Read {
        let grammar = &self.sent;
        match &mut self.state {
            State::Http1(http) => http.sent(grammar, record, kind, bytes),
            State::Ws(ws) => ws.sent(grammar, kind, bytes),
            State::Tws(tws) => tws.sent(grammar, kind, bytes),
            State::Ftp(ftp) => ftp.sent(kind, bytes),
            State::Ntp(ntp) => ntp.sent(grammar, kind, bytes),
        }
    }
}

/// A stream's state at its opening, and whether its units are HTTP exchanges.
fn state_of(transport: &str) -> Result<(State, bool), SetUp> {
    match transport {
        transport::http1::TRANSPORT => Ok((State::Http1(Http1::default()), true)),
        transport::ws::TRANSPORT => Ok((State::Ws(Ws::default()), false)),
        transport::tws::TRANSPORT => Ok((State::Tws(Tws::default()), false)),
        transport::ftp::TRANSPORT => Ok((State::Ftp(Ftp::default()), false)),
        transport::ntp::TRANSPORT => Ok((State::Ntp(Ntp::default()), false)),
        other => Err(SetUp::Transport {
            transport: other.to_owned(),
        }),
    }
}

// --- what every transport's own frames are ------------------------------------------------------

fn unknown_kind(transport: &str, direction: &str, kind: u8) -> Read {
    Read::Transport {
        tree: Err(Refusal::UnknownVariant {
            field: "frame_kind",
            value: format!("{transport}: no {direction} frame of kind {kind}"),
        }),
    }
}

fn addresses(bytes: &[u8]) -> Read {
    Read::Transport {
        tree: form_node("endpoints", Endpoints::decode(bytes), Endpoints::node),
    }
}

fn peer_verification(bytes: &[u8]) -> Read {
    Read::Transport {
        tree: form_node(
            "peer_verification",
            PeerVerification::decode(bytes),
            PeerVerification::node,
        ),
    }
}

fn backlog(bytes: &[u8]) -> Read {
    Read::Transport {
        tree: form_node(
            "backlog_interval",
            BacklogInterval::decode(bytes),
            BacklogInterval::node,
        ),
    }
}

fn malformed(bytes: &[u8]) -> Read {
    Read::Malformed {
        tree: form_node(
            "partial_unit",
            PartialUnit::decode(bytes),
            PartialUnit::node,
        ),
    }
}

/// A frame of the transport's own whose bytes are what it states, under one name.
fn own_bytes(name: &[u8], bytes: &[u8]) -> Read {
    Read::Transport {
        tree: Ok(Node::Object {
            members: vec![member(name, node_text(bytes))],
        }),
    }
}

/// An end frame carries no bytes.
fn end_of_unit(bytes: &[u8]) -> Result<(), Refusal> {
    if bytes.is_empty() {
        Ok(())
    } else {
        Err(Refusal::BadFraming {
            part: "unit_end",
            detail: format!("an end frame of {} bytes; an end carries none", bytes.len()),
        })
    }
}

/// The parts of a unit so far, taken: the unit is at its end.
fn whole_unit(parts: &mut Vec<u8>) -> Vec<u8> {
    std::mem::take(parts)
}

/// The key a head's credentials were made with: the one key its markers name, or none where they
/// name no key. A head whose markers name two keys is no one key's: refused, never read as a head
/// that went under none.
fn credential_of(headers: &[(String, String)]) -> Result<Option<Text>, Refusal> {
    let mut named: Option<String> = None;
    for (_, value) in headers {
        let Some(key) = Marker::read(value.as_bytes()).and_then(|marker| marker.key()) else {
            continue;
        };
        match &named {
            None => named = Some(key),
            Some(seen) if *seen == key => {}
            Some(seen) => {
                return Err(Refusal::BadFraming {
                    part: "credential_markers",
                    detail: format!(
                        "the head's markers name two keys, {seen} and {key}, so it is no one \
                         key's"
                    ),
                })
            }
        }
    }
    Ok(named.map(|key| Text::from_bytes(key.as_bytes())))
}

// --- HTTP/1.1 ------------------------------------------------------------------------------------

/// The request a response answers.
struct Asked {
    record: u64,
    method: String,
    target: String,
    /// The request's body, and the sent grammar it was read in, to be read again for the
    /// exchange's tree: the same bytes in the same grammar, because a tree is not copied.
    body: Vec<u8>,
    grammar: crate::Grammar,
    /// The key the request's credentials were made with, where its head names one.
    credential: Option<Text>,
}

#[derive(Default)]
struct Http1 {
    request: Vec<u8>,
    request_record: Option<u64>,
    asked: Option<Asked>,
    head: Vec<u8>,
    response: Option<Result<http1::ResponseHead, Refusal>>,
    body: Vec<u8>,
}

impl Http1 {
    fn received(&mut self, grammar: &crate::Grammar, kind: u8, bytes: &[u8]) -> Read {
        match kind {
            transport::http1::ADDRESSES => addresses(bytes),
            transport::http1::PEER_VERIFICATION => peer_verification(bytes),
            transport::http1::RESPONSE_HEAD_PART => {
                self.head.extend_from_slice(bytes);
                Read::Part
            }
            transport::http1::RESPONSE_HEAD_END => {
                let head = whole_unit(&mut self.head);
                match end_of_unit(bytes).and_then(|()| http1::response_head(&head)) {
                    // An interim response (RFC 9110 section 15.2) is a head alone, the
                    // transport's own; the final response to the same request follows it. A 101
                    // switches the connection's protocol and is no interim response.
                    Ok(head) if (100..200).contains(&head.status) && head.status != 101 => {
                        Read::Transport {
                            tree: Ok(crate::tree::http_response_node(
                                head.status,
                                &head.headers,
                                Node::Null,
                            )),
                        }
                    }
                    read => {
                        self.response = Some(read);
                        Read::Part
                    }
                }
            }
            transport::http1::BODY_PART => {
                self.body.extend_from_slice(bytes);
                Read::Part
            }
            transport::http1::BODY_END => {
                // The exchange's key is its request's.
                let credential = self
                    .asked
                    .as_ref()
                    .and_then(|asked| asked.credential.clone());
                Read::Whole {
                    tree: self.exchange(grammar, bytes),
                    credential,
                }
            }
            transport::http1::PARTIAL_OR_MALFORMED => {
                self.head.clear();
                self.response = None;
                self.body.clear();
                self.asked = None;
                malformed(bytes)
            }
            other => unknown_kind(transport::http1::TRANSPORT, "received", other),
        }
    }

    fn sent(&mut self, grammar: &crate::Grammar, record: u64, kind: u8, bytes: &[u8]) -> Read {
        match kind {
            transport::http1::REQUEST_PART => {
                if self.request_record.is_none() {
                    self.request_record = Some(record);
                }
                self.request.extend_from_slice(bytes);
                Read::Part
            }
            transport::http1::REQUEST_END => {
                let tree = self.request(grammar, bytes);
                Read::Whole {
                    tree,
                    credential: self
                        .asked
                        .as_ref()
                        .and_then(|asked| asked.credential.clone()),
                }
            }
            other => unknown_kind(transport::http1::TRANSPORT, "sent", other),
        }
    }

    /// The request the desk sent is whole: its tree, and it is what the next response answers.
    fn request(&mut self, grammar: &crate::Grammar, end: &[u8]) -> Result<Node, Refusal> {
        let request = whole_unit(&mut self.request);
        let record = self.request_record.take();
        self.asked = None;
        end_of_unit(end)?;
        let Some(record) = record else {
            return Err(Refusal::MissingField {
                field: "request_part",
            });
        };
        let Some(split) = http1::head_end(&request) else {
            return Err(Refusal::Truncated {
                part: "http_request_head",
                needed: request.len() + 1,
                actual: request.len(),
            });
        };
        let (head, body) = request.split_at(split);
        let head = http1::request_head(head)?;
        let credential = credential_of(&head.headers)?;
        let tree = crate::tree::http_request_node(
            record,
            &head.method,
            &head.target,
            body_tree(grammar, body)?,
        )?;
        self.asked = Some(Asked {
            record,
            method: head.method,
            target: head.target,
            body: body.to_vec(),
            grammar: grammar.clone(),
            credential,
        });
        Ok(tree)
    }

    /// The response is whole: the exchange's tree, the request it answers and the response, its
    /// body decoded in its content coding and read in the channel's grammar.
    fn exchange(&mut self, grammar: &crate::Grammar, end: &[u8]) -> Result<Node, Refusal> {
        let body = whole_unit(&mut self.body);
        let response = self.response.take();
        let asked = self.asked.take();
        let end = BodyEnd::decode(end).map_err(|fault| fault.refusal("http_body_end"))?;
        let stated = match &end {
            BodyEnd::StatedLength(length) => Some(*length),
            BodyEnd::FinalChunk { total_bytes, .. } | BodyEnd::ConnectionClose { total_bytes } => {
                Some(*total_bytes)
            }
            BodyEnd::NoBody => None,
        };
        let held = u64::try_from(body.len()).expect("a length in memory fits 64 bits");
        if stated.is_some_and(|stated| stated != held) || (stated.is_none() && held != 0) {
            return Err(Refusal::BadFraming {
                part: "http_body_end",
                detail: format!("the body's end states {stated:?} bytes, and {held} arrived"),
            });
        }
        let Some(asked) = asked else {
            return Err(Refusal::MissingField { field: "request" });
        };
        let head = match response {
            Some(head) => head?,
            None => {
                return Err(Refusal::MissingField {
                    field: "response_head",
                })
            }
        };
        let decoded = http1::decoded_body(http1::content_coding(&head.headers)?, body)?;
        // A response with no content has no body to read (RFC 9110 section 6.4).
        let body_node = if decoded.is_empty() {
            None
        } else {
            Some(crate::project_grammar_node(grammar, &decoded)?)
        };
        crate::tree::http_exchange_node(
            asked.record,
            &asked.method,
            &asked.target,
            body_tree(&asked.grammar, &asked.body)?,
            head.status,
            &head.headers,
            body_node,
        )
    }
}

/// The tree of a request's body in the sent grammar, where the request has one.
fn body_tree(grammar: &crate::Grammar, body: &[u8]) -> Result<Option<Node>, Refusal> {
    if body.is_empty() {
        Ok(None)
    } else {
        crate::project_grammar_node(grammar, body).map(Some)
    }
}

// --- WebSocket -----------------------------------------------------------------------------------

#[derive(Default)]
struct Ws {
    head: Vec<u8>,
    received: Vec<u8>,
    sent: Vec<u8>,
    /// The key the stream's opening was signed with, where its upgrade request names one.
    credential: Option<Text>,
    /// Why the stream's opening names no one key, where it could not be read: then the key every
    /// message on the stream went under is unknown.
    unopened: Option<String>,
}

/// A message's end carries its opcode: text or binary.
fn message_end(bytes: &[u8]) -> Result<(), Refusal> {
    match bytes {
        [transport::ws::OPCODE_TEXT] | [transport::ws::OPCODE_BINARY] => Ok(()),
        other => Err(Refusal::BadFraming {
            part: "ws_message_end",
            detail: format!("{other:?} is not the opcode of a text or binary message"),
        }),
    }
}

fn control(name: &[u8], bytes: &[u8]) -> Read {
    own_bytes(name, bytes)
}

impl Ws {
    /// The stream's opening was read, naming its key or none. A message on a stream whose opening
    /// could not be read went under a key nobody can say, so it is refused, never read as a
    /// message that went under no key.
    fn opened(&self) -> Result<(), Refusal> {
        match &self.unopened {
            None => Ok(()),
            Some(why) => Err(Refusal::BadFraming {
                part: "ws_upgrade_request",
                detail: format!(
                    "the stream's opening names no one key, so whose message this is is \
                     unknown: {why}"
                ),
            }),
        }
    }

    fn received(&mut self, grammar: &crate::Grammar, kind: u8, bytes: &[u8]) -> Read {
        use transport::ws;
        match kind {
            ws::ADDRESSES => addresses(bytes),
            ws::PEER_VERIFICATION => peer_verification(bytes),
            ws::UPGRADE_RESPONSE_PART => {
                self.head.extend_from_slice(bytes);
                Read::Part
            }
            ws::UPGRADE_RESPONSE_END => {
                let head = whole_unit(&mut self.head);
                Read::Transport {
                    tree: end_of_unit(bytes)
                        .and_then(|()| http1::response_head(&head))
                        .map(|head| {
                            crate::tree::http_response_node(head.status, &head.headers, Node::Null)
                        }),
                }
            }
            ws::MESSAGE_PART => {
                self.received.extend_from_slice(bytes);
                Read::Part
            }
            ws::MESSAGE_END => {
                let message = whole_unit(&mut self.received);
                Read::Whole {
                    tree: self
                        .opened()
                        .and_then(|()| message_end(bytes))
                        .and_then(|()| crate::project_grammar_node(grammar, &message)),
                    credential: self.credential.clone(),
                }
            }
            ws::PING => control(b"ping", bytes),
            ws::PONG => control(b"pong", bytes),
            ws::CLOSE => control(b"close", bytes),
            ws::PARTIAL_OR_MALFORMED => {
                self.received.clear();
                malformed(bytes)
            }
            ws::BACKLOG => backlog(bytes),
            other => unknown_kind(ws::TRANSPORT, "received", other),
        }
    }

    fn sent(&mut self, grammar: &crate::Grammar, kind: u8, bytes: &[u8]) -> Read {
        use transport::ws;
        match kind {
            ws::UPGRADE_REQUEST => {
                // The opening's key, where its request names one. An opening that is no request
                // head, or whose markers name two keys, names no one key: it is refused, and so is
                // every message after it on the stream.
                match http1::request_head(bytes).and_then(|head| credential_of(&head.headers)) {
                    Ok(credential) => {
                        self.credential = credential;
                        self.unopened = None;
                        own_bytes(b"upgradeRequest", bytes)
                    }
                    Err(refusal) => {
                        self.credential = None;
                        self.unopened = Some(refusal.to_string());
                        Read::Transport { tree: Err(refusal) }
                    }
                }
            }
            ws::MESSAGE_PART => {
                self.sent.extend_from_slice(bytes);
                Read::Part
            }
            ws::MESSAGE_END => {
                let message = whole_unit(&mut self.sent);
                Read::Whole {
                    tree: self
                        .opened()
                        .and_then(|()| message_end(bytes))
                        .and_then(|()| crate::project_grammar_node(grammar, &message)),
                    credential: self.credential.clone(),
                }
            }
            ws::PING => control(b"ping", bytes),
            ws::PONG => control(b"pong", bytes),
            ws::CLOSE => control(b"close", bytes),
            other => unknown_kind(ws::TRANSPORT, "sent", other),
        }
    }
}

// --- TWS API socket ------------------------------------------------------------------------------

#[derive(Default)]
struct Tws {
    /// The server's reply to the opening has been received: it is the first unit received.
    answered: bool,
    received: Vec<u8>,
    sent: Vec<u8>,
}

impl Tws {
    fn received(&mut self, grammar: &crate::Grammar, kind: u8, bytes: &[u8]) -> Read {
        use transport::tws;
        match kind {
            tws::ADDRESSES => addresses(bytes),
            tws::UNIT_PART => {
                self.received.extend_from_slice(bytes);
                Read::Part
            }
            tws::UNIT_END => {
                let unit = whole_unit(&mut self.received);
                let first = !self.answered;
                self.answered = true;
                Read::Whole {
                    credential: None,
                    tree: end_of_unit(bytes).and_then(|()| {
                        if first {
                            crate::project_handshake_node(grammar.name(), &unit)
                        } else {
                            crate::project_grammar_node(grammar, &unit)
                        }
                    }),
                }
            }
            tws::PARTIAL_OR_MALFORMED => {
                self.received.clear();
                malformed(bytes)
            }
            tws::BACKLOG => backlog(bytes),
            other => unknown_kind(tws::TRANSPORT, "received", other),
        }
    }

    fn sent(&mut self, grammar: &crate::Grammar, kind: u8, bytes: &[u8]) -> Read {
        use transport::tws;
        match kind {
            tws::CLIENT_OPENING => own_bytes(b"opening", bytes),
            tws::SESSION_UNIT => own_bytes(b"sessionUnit", bytes),
            tws::UNIT_PART => {
                self.sent.extend_from_slice(bytes);
                Read::Part
            }
            tws::UNIT_END => {
                let unit = whole_unit(&mut self.sent);
                Read::Whole {
                    tree: end_of_unit(bytes)
                        .and_then(|()| crate::project_grammar_node(grammar, &unit)),
                    credential: None,
                }
            }
            other => unknown_kind(tws::TRANSPORT, "sent", other),
        }
    }
}

// --- FTP -----------------------------------------------------------------------------------------

/// A command that opens a transfer: its verb and its argument.
struct Command {
    verb: String,
    argument: String,
}

impl Command {
    fn node(&self) -> Node {
        Node::Object {
            members: vec![
                member(b"verb", node_text(self.verb.as_bytes())),
                member(b"argument", node_text(self.argument.as_bytes())),
            ],
        }
    }
}

/// The tree of a command line that opens a transfer, as a sent one is read: what
/// [`crate::encode`] reads back the command it writes with.
pub(crate) fn command_node(line: &[u8]) -> Result<Node, Refusal> {
    command_of(line).map(|command| command.node())
}

/// A command line (RFC 959 section 5.3): a verb of upper-case letters, a space and its argument
/// where it has one, and the line's end.
fn command_of(line: &[u8]) -> Result<Command, Refusal> {
    let text = std::str::from_utf8(line).map_err(|_| Refusal::InvalidUtf8)?;
    let Some((body, "")) = text.split_once("\r\n") else {
        return Err(Refusal::BadFraming {
            part: "ftp_command",
            detail: "a command line is one line, ended by CRLF".to_owned(),
        });
    };
    let (verb, argument) = match body.split_once(' ') {
        Some((verb, argument)) => (verb, argument),
        None => (body, ""),
    };
    if verb.is_empty() || !verb.bytes().all(|byte| byte.is_ascii_uppercase()) {
        return Err(Refusal::BadFieldType {
            field: "ftp_command_verb",
            expected: "upper-case letters",
        });
    }
    Ok(Command {
        verb: verb.to_owned(),
        argument: argument.to_owned(),
    })
}

#[derive(Default)]
struct Ftp {
    command: Vec<u8>,
    /// The command that opened the transfer in progress.
    transfer: Option<Command>,
    data: Vec<u8>,
}

impl Ftp {
    fn received(&mut self, grammar: &crate::Grammar, kind: u8, bytes: &[u8]) -> Read {
        use transport::ftp;
        match kind {
            ftp::ADDRESSES | ftp::DATA_ADDRESSES => addresses(bytes),
            ftp::CONTROL_RECEIVED_PART => own_bytes(b"control", bytes),
            ftp::DATA_PART => {
                self.data.extend_from_slice(bytes);
                Read::Part
            }
            ftp::DATA_END => Read::Whole {
                tree: self.transfer(grammar, bytes),
                credential: None,
            },
            ftp::PARTIAL_OR_MALFORMED => {
                self.data.clear();
                self.transfer = None;
                malformed(bytes)
            }
            other => unknown_kind(ftp::TRANSPORT, "received", other),
        }
    }

    fn sent(&mut self, kind: u8, bytes: &[u8]) -> Read {
        use transport::ftp;
        match kind {
            ftp::CONTROL_SENT => own_bytes(b"control", bytes),
            ftp::TRANSFER_COMMAND_PART => {
                self.command.extend_from_slice(bytes);
                Read::Part
            }
            ftp::TRANSFER_COMMAND_END => {
                let line = whole_unit(&mut self.command);
                self.transfer = None;
                Read::Whole {
                    credential: None,
                    tree: end_of_unit(bytes)
                        .and_then(|()| command_of(&line))
                        .map(|command| {
                            let node = command.node();
                            self.transfer = Some(command);
                            node
                        }),
                }
            }
            other => unknown_kind(ftp::TRANSPORT, "sent", other),
        }
    }

    /// The transfer is at its end: its tree, the command that opened it, how it ended, and its
    /// content in the channel's grammar, read by that command. A transfer the control
    /// connection did not complete holds no whole content.
    fn transfer(&mut self, grammar: &crate::Grammar, end: &[u8]) -> Result<Node, Refusal> {
        let data = whole_unit(&mut self.data);
        let command = self.transfer.take();
        let end = TransferEnd::decode(end).map_err(|fault| fault.refusal("ftp_transfer_end"))?;
        let Some(command) = command else {
            return Err(Refusal::MissingField {
                field: "ftp_transfer_command",
            });
        };
        match &end {
            TransferEnd::Completed { total_bytes, .. } => {
                let held = u64::try_from(data.len()).expect("a length in memory fits 64 bits");
                if *total_bytes != held {
                    return Err(Refusal::BadFraming {
                        part: "ftp_transfer_end",
                        detail: format!(
                            "the transfer's end states {total_bytes} bytes, and {held} arrived"
                        ),
                    });
                }
            }
            TransferEnd::NotCompleted { .. } | TransferEnd::Interrupted { .. } => {
                return Err(Refusal::BadFraming {
                    part: "ftp_transfer",
                    detail: format!("the transfer did not complete: {end:?}"),
                });
            }
        }
        let content =
            crate::project_transfer_node(grammar.name(), &command.verb, &command.argument, &data)?;
        Ok(Node::Object {
            members: vec![
                member(b"command", command.node()),
                member(b"end", end.node()),
                member(b"content", content),
            ],
        })
    }
}

// --- NTP -----------------------------------------------------------------------------------------

#[derive(Default)]
struct Ntp {
    sent: Vec<u8>,
}

fn ntp_received(grammar: &crate::Grammar, kind: u8, bytes: &[u8]) -> Read {
    use transport::ntp;
    match kind {
        ntp::ADDRESSES => addresses(bytes),
        ntp::SERVER_DATAGRAM => Read::Whole {
            tree: crate::project_grammar_node(grammar, bytes),
            credential: None,
        },
        other => unknown_kind(ntp::TRANSPORT, "received", other),
    }
}

#[cfg(test)]
mod tests;

impl Ntp {
    fn sent(&mut self, grammar: &crate::Grammar, kind: u8, bytes: &[u8]) -> Read {
        use transport::ntp;
        match kind {
            ntp::CLIENT_DATAGRAM => {
                self.sent.extend_from_slice(bytes);
                Read::Part
            }
            ntp::CLIENT_DATAGRAM_END => {
                let datagram = whole_unit(&mut self.sent);
                Read::Whole {
                    tree: end_of_unit(bytes)
                        .and_then(|()| crate::project_grammar_node(grammar, &datagram)),
                    credential: None,
                }
            }
            other => unknown_kind(ntp::TRANSPORT, "sent", other),
        }
    }
}
