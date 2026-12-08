//! HTTP/1.1 message heads (RFC 9112): the one reader of a request's and a response's head, of
//! how a response's body is framed, and of the content coding a body is in.
//!
//! The transport reads a response head with it to know where the body ends, and
//! [`crate::framing`] reads both heads with it to make an exchange's tree. A head is cut at its
//! line ends and each header's name compared whole, without regard to case (RFC 9110 section
//! 5.1).

use crate::Refusal;

/// The end of a head in these bytes: the index just past its empty line (`\r\n\r\n`).
pub fn head_end(bytes: &[u8]) -> Option<usize> {
    bytes
        .windows(4)
        .position(|window| window == b"\r\n\r\n")
        .map(|index| index + 4)
}

/// A request's head.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RequestHead {
    pub method: String,
    pub target: String,
    pub headers: Vec<(String, String)>,
}

/// A response's head.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResponseHead {
    pub status: u16,
    pub reason: String,
    pub headers: Vec<(String, String)>,
    /// The origin will close the connection after this response: HTTP/1.0 without
    /// `keep-alive`, or a `close` connection option (RFC 9112 section 9.6).
    pub closes: bool,
}

fn header_fields(fields: &[httparse::Header<'_>]) -> Result<Vec<(String, String)>, Refusal> {
    fields
        .iter()
        .map(|field| {
            let value = std::str::from_utf8(field.value).map_err(|_| Refusal::BadFraming {
                part: "http_header_value",
                detail: format!("the value of header {:?} is not UTF-8", field.name),
            })?;
            Ok((field.name.to_owned(), value.trim().to_owned()))
        })
        .collect()
}

fn too_many_headers(count: usize) -> Refusal {
    Refusal::BadFraming {
        part: "http_head",
        detail: format!("more than {count} header fields"),
    }
}

/// Read a request head: its request line and its header fields, through the empty line.
pub fn request_head(raw: &[u8]) -> Result<RequestHead, Refusal> {
    // A head of n bytes holds fewer than n / 2 header fields, each line at least `x:` and CRLF.
    let room = raw.len() / 2 + 1;
    let mut fields = vec![httparse::EMPTY_HEADER; room];
    let mut request = httparse::Request::new(&mut fields);
    match request.parse(raw) {
        Ok(httparse::Status::Complete(length)) if length == raw.len() => {}
        Ok(httparse::Status::Complete(length)) => {
            return Err(Refusal::BadFraming {
                part: "http_request_head",
                detail: format!("{} bytes after the head", raw.len() - length),
            })
        }
        Ok(httparse::Status::Partial) => {
            return Err(Refusal::Truncated {
                part: "http_request_head",
                needed: raw.len() + 1,
                actual: raw.len(),
            })
        }
        Err(httparse::Error::TooManyHeaders) => return Err(too_many_headers(room)),
        Err(error) => {
            return Err(Refusal::BadFraming {
                part: "http_request_head",
                detail: error.to_string(),
            })
        }
    }
    let (Some(method), Some(target)) = (request.method, request.path) else {
        return Err(Refusal::MissingField {
            field: "request_line",
        });
    };
    Ok(RequestHead {
        method: method.to_owned(),
        target: target.to_owned(),
        headers: header_fields(request.headers)?,
    })
}

/// Read a response head: its status line and its header fields, through the empty line.
pub fn response_head(raw: &[u8]) -> Result<ResponseHead, Refusal> {
    let room = raw.len() / 2 + 1;
    let mut fields = vec![httparse::EMPTY_HEADER; room];
    let mut response = httparse::Response::new(&mut fields);
    match response.parse(raw) {
        Ok(httparse::Status::Complete(length)) if length == raw.len() => {}
        Ok(httparse::Status::Complete(length)) => {
            return Err(Refusal::BadFraming {
                part: "http_response_head",
                detail: format!("{} bytes after the head", raw.len() - length),
            })
        }
        Ok(httparse::Status::Partial) => {
            return Err(Refusal::Truncated {
                part: "http_response_head",
                needed: raw.len() + 1,
                actual: raw.len(),
            })
        }
        Err(httparse::Error::TooManyHeaders) => return Err(too_many_headers(room)),
        Err(error) => {
            return Err(Refusal::BadFraming {
                part: "http_response_head",
                detail: error.to_string(),
            })
        }
    }
    let Some(status) = response.code else {
        return Err(Refusal::MissingField {
            field: "status_code",
        });
    };
    let reason = match response.reason {
        Some(reason) => reason.to_owned(),
        None => String::new(),
    };
    let headers = header_fields(response.headers)?;
    let http_10 = response.version == Some(0);
    let mut close = false;
    let mut keep_alive = false;
    for (name, value) in &headers {
        if name.eq_ignore_ascii_case("connection") {
            for option in value.split(',') {
                let option = option.trim();
                if option.eq_ignore_ascii_case("close") {
                    close = true;
                } else if option.eq_ignore_ascii_case("keep-alive") {
                    keep_alive = true;
                }
            }
        }
    }
    let closes = close || (http_10 && !keep_alive);
    Ok(ResponseHead {
        status,
        reason,
        headers,
        closes,
    })
}

/// How a response's body is framed (RFC 9112 section 6.3).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BodyFraming {
    /// No body, by rule: the response to a `HEAD`, a 1xx, 204 or 304.
    NoBody,
    /// `Content-Length` bytes.
    Length(u64),
    /// The chunked transfer coding.
    Chunked,
    /// To the connection's close.
    ToClose,
}

/// How the body of a response to a request of this method is framed, by its status and head.
pub fn body_framing(
    method: &str,
    status: u16,
    headers: &[(String, String)],
) -> Result<BodyFraming, Refusal> {
    if method == "HEAD" || (100..200).contains(&status) || status == 204 || status == 304 {
        return Ok(BodyFraming::NoBody);
    }
    let mut codings: Vec<String> = Vec::new();
    let mut lengths: Vec<u64> = Vec::new();
    for (name, value) in headers {
        if name.eq_ignore_ascii_case("transfer-encoding") {
            for coding in value.split(',') {
                let coding = coding.trim();
                if !coding.is_empty() {
                    codings.push(coding.to_ascii_lowercase());
                }
            }
        } else if name.eq_ignore_ascii_case("content-length") {
            for length in value.split(',') {
                let length = length
                    .trim()
                    .parse::<u64>()
                    .map_err(|_| Refusal::BadFraming {
                        part: "content_length",
                        detail: format!("{value:?} is not a length"),
                    })?;
                lengths.push(length);
            }
        }
    }
    if !codings.is_empty() {
        if !lengths.is_empty() {
            return Err(Refusal::BadFraming {
                part: "http_body_framing",
                detail: "both Transfer-Encoding and Content-Length".to_owned(),
            });
        }
        return match codings.as_slice() {
            [only] if only == "chunked" => Ok(BodyFraming::Chunked),
            other => Err(Refusal::UnknownVariant {
                field: "transfer_encoding",
                value: other.join(", "),
            }),
        };
    }
    match lengths.split_first() {
        Some((first, rest)) => {
            if rest.iter().any(|other| other != first) {
                return Err(Refusal::BadFraming {
                    part: "content_length",
                    detail: format!("lengths that differ: {lengths:?}"),
                });
            }
            Ok(BodyFraming::Length(*first))
        }
        None => Ok(BodyFraming::ToClose),
    }
}

/// The content codings this reader decodes, as a request's `Accept-Encoding` states them (RFC
/// 9110 section 12.5.3): a response is asked for in no other.
pub const ACCEPTED_CODINGS: &str = "gzip, deflate";

/// The content coding a body is in (RFC 9110 section 8.4).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ContentCoding {
    Identity,
    Gzip,
    Deflate,
}

/// The content coding a head states for its body. One coding at most is read; a coding this
/// reader has no decoder for is refused.
pub fn content_coding(headers: &[(String, String)]) -> Result<ContentCoding, Refusal> {
    let mut codings: Vec<String> = Vec::new();
    for (name, value) in headers {
        if name.eq_ignore_ascii_case("content-encoding") {
            for coding in value.split(',') {
                let coding = coding.trim().to_ascii_lowercase();
                if !coding.is_empty() && coding != "identity" {
                    codings.push(coding);
                }
            }
        }
    }
    match codings.as_slice() {
        [] => Ok(ContentCoding::Identity),
        [only] if only == "gzip" || only == "x-gzip" => Ok(ContentCoding::Gzip),
        [only] if only == "deflate" => Ok(ContentCoding::Deflate),
        other => Err(Refusal::UnknownVariant {
            field: "content_encoding",
            value: other.join(", "),
        }),
    }
}

/// A body's bytes in its content coding, decoded.
pub fn decoded_body(coding: ContentCoding, body: Vec<u8>) -> Result<Vec<u8>, Refusal> {
    let decoded = match coding {
        ContentCoding::Identity => return Ok(body),
        ContentCoding::Gzip => crate::gzip::decode_gzip(&body),
        ContentCoding::Deflate => crate::gzip::decode_deflate(&body),
    };
    decoded.map_err(|error| Refusal::BadFraming {
        part: "content_coding",
        detail: error.0,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn heads_are_read_whole_and_a_body_s_framing_follows_its_head() {
        let raw = b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: close\r\n\r\n";
        assert_eq!(head_end(raw), Some(raw.len()));
        let head = response_head(raw).unwrap();
        assert_eq!(head.status, 200);
        assert!(head.closes);
        assert_eq!(
            body_framing("GET", head.status, &head.headers),
            Ok(BodyFraming::Length(2))
        );
        assert_eq!(
            body_framing("HEAD", 200, &head.headers),
            Ok(BodyFraming::NoBody)
        );
        let chunked = vec![("Transfer-Encoding".to_owned(), "chunked".to_owned())];
        assert_eq!(body_framing("GET", 200, &chunked), Ok(BodyFraming::Chunked));
        assert_eq!(body_framing("GET", 200, &[]), Ok(BodyFraming::ToClose));
        let request = request_head(b"GET /a?b=c HTTP/1.1\r\nHost: x\r\n\r\n").unwrap();
        assert_eq!(request.method, "GET");
        assert_eq!(request.target, "/a?b=c");
        // A head not yet ended, and bytes after one, are refused.
        assert!(response_head(b"HTTP/1.1 200 OK\r\n").is_err());
        assert!(response_head(b"HTTP/1.1 200 OK\r\n\r\nx").is_err());
        let gzip = vec![("Content-Encoding".to_owned(), "gzip".to_owned())];
        assert_eq!(content_coding(&gzip), Ok(ContentCoding::Gzip));
        let brotli = vec![("Content-Encoding".to_owned(), "br".to_owned())];
        assert!(content_coding(&brotli).is_err());
    }
}
