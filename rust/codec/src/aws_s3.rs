//! Amazon S3's `ListObjectsV2` reply: the `ListBucketResult` document of the 2006-03-01 API.
//!
//! The tree is the document's own: each element under its own name, every leaf as the text
//! written, nothing left out. The elements the API names as lists (`Contents` and
//! `CommonPrefixes` of the result, `ChecksumAlgorithm` of an object) are arrays.

use crate::tree::Node;
use crate::xml;
use crate::Refusal;

pub const GRAMMAR_LIST_OBJECTS_V2: &str = "aws/s3/list-objects-v2";

/// The namespace the 2006-03-01 API writes on the root element.
pub const NAMESPACE: &str = "http://s3.amazonaws.com/doc/2006-03-01/";

const ROOT: &str = "ListBucketResult";

const LISTS: &[(&str, &str)] = &[
    (ROOT, "Contents"),
    (ROOT, "CommonPrefixes"),
    ("Contents", "ChecksumAlgorithm"),
];

/// The tree of one `ListObjectsV2` reply body, or how the bytes are not one.
pub fn project_list_objects_v2_node(bytes: &[u8]) -> Result<Node, Refusal> {
    let document = xml::read(bytes, LISTS)?;
    if document.root != ROOT {
        return Err(Refusal::UnknownVariant {
            field: "xml_root",
            value: document.root,
        });
    }
    match document.attributes.as_slice() {
        [] => {}
        [(name, value)] if name == "xmlns" && value == NAMESPACE => {}
        _ => {
            return Err(Refusal::BadFraming {
                part: "xml_root",
                detail: format!(
                    "`{ROOT}` carries attributes other than the API's namespace: {:?}",
                    document.attributes
                ),
            })
        }
    }
    match document.content {
        Node::Object { members } => Ok(Node::Object { members }),
        Node::Text { .. }
        | Node::Array { .. }
        | Node::Number { .. }
        | Node::Flag { .. }
        | Node::Null => Err(Refusal::BadFraming {
            part: "xml_root",
            detail: format!("`{ROOT}` holds no element"),
        }),
    }
}

/// What a client paging a listing reads of one reply: the keys, whether more follow, and the
/// token the next request carries.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Listing {
    pub keys: Vec<String>,
    pub is_truncated: bool,
    pub next_continuation_token: Option<String>,
}

fn text(node: &Node, field: &'static str) -> Result<String, Refusal> {
    match node {
        Node::Text { bytes } => match std::str::from_utf8(bytes.bytes()) {
            Ok(text) => Ok(text.to_owned()),
            Err(_) => Err(Refusal::InvalidUtf8),
        },
        Node::Object { .. }
        | Node::Array { .. }
        | Node::Number { .. }
        | Node::Flag { .. }
        | Node::Null => Err(Refusal::BadFieldType {
            field,
            expected: "an element holding text",
        }),
    }
}

/// Read a listing's keys and its paging state. `IsTruncated` is stated by every reply; a reply
/// that is truncated states `NextContinuationToken`.
pub fn listing(bytes: &[u8]) -> Result<Listing, Refusal> {
    let Node::Object { members } = project_list_objects_v2_node(bytes)? else {
        return Err(Refusal::BadFraming {
            part: "xml_root",
            detail: format!("`{ROOT}` holds no element"),
        });
    };
    let mut keys = Vec::new();
    let mut is_truncated = None;
    let mut next_continuation_token = None;
    for member in &members {
        if member.key.is(b"Contents") {
            let Node::Array { items } = &member.value else {
                return Err(Refusal::BadFieldType {
                    field: "Contents",
                    expected: "a list of objects",
                });
            };
            for item in items {
                let Node::Object { members: object } = item else {
                    return Err(Refusal::BadFieldType {
                        field: "Contents",
                        expected: "an object's elements",
                    });
                };
                let Some(key) = object.iter().find(|m| m.key.is(b"Key")) else {
                    return Err(Refusal::MissingField { field: "Key" });
                };
                keys.push(text(&key.value, "Key")?);
            }
        } else if member.key.is(b"IsTruncated") {
            is_truncated = Some(match text(&member.value, "IsTruncated")?.as_str() {
                "true" => true,
                "false" => false,
                other => {
                    return Err(Refusal::UnknownVariant {
                        field: "IsTruncated",
                        value: other.to_owned(),
                    })
                }
            });
        } else if member.key.is(b"NextContinuationToken") {
            next_continuation_token = Some(text(&member.value, "NextContinuationToken")?);
        }
    }
    let Some(is_truncated) = is_truncated else {
        return Err(Refusal::MissingField {
            field: "IsTruncated",
        });
    };
    if is_truncated && next_continuation_token.is_none() {
        return Err(Refusal::MissingField {
            field: "NextContinuationToken",
        });
    }
    Ok(Listing {
        keys,
        is_truncated,
        next_continuation_token,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The sample reply of the API reference, "Using a continuation token".
    const TRUNCATED: &[u8] = b"<ListBucketResult xmlns=\"http://s3.amazonaws.com/doc/2006-03-01/\">\n  <Name>bucket</Name>\n  <Prefix></Prefix>\n  <NextContinuationToken>1ueGcxLPRx1Tr/XYExHnhbYLgveDs2J/wm36Hy4vbOwM=</NextContinuationToken>\n  <KeyCount>1000</KeyCount>\n  <MaxKeys>1000</MaxKeys>\n  <IsTruncated>true</IsTruncated>\n  <Contents>\n    <Key>happyface.jpg</Key>\n    <LastModified>2014-11-21T19:40:05.000Z</LastModified>\n    <ETag>&quot;70ee1738b6b21e2c8a43f3a5ab0eee71&quot;</ETag>\n    <Size>11</Size>\n    <StorageClass>STANDARD</StorageClass>\n  </Contents>\n</ListBucketResult>";

    #[test]
    fn the_reference_s_sample_reply_is_read_whole() {
        let Node::Object { members } = project_list_objects_v2_node(TRUNCATED).expect("a listing")
        else {
            panic!("an object");
        };
        let keys: Vec<&[u8]> = members.iter().map(|m| m.key.bytes()).collect();
        assert_eq!(
            keys,
            vec![
                &b"Name"[..],
                b"Prefix",
                b"NextContinuationToken",
                b"KeyCount",
                b"MaxKeys",
                b"IsTruncated",
                b"Contents"
            ]
        );
        let read = listing(TRUNCATED).expect("paging state");
        assert_eq!(read.keys, vec!["happyface.jpg".to_owned()]);
        assert!(read.is_truncated);
        assert_eq!(
            read.next_continuation_token.as_deref(),
            Some("1ueGcxLPRx1Tr/XYExHnhbYLgveDs2J/wm36Hy4vbOwM=")
        );
    }

    #[test]
    fn a_document_that_is_not_the_listing_is_refused() {
        // Another root, another namespace, a truncated listing with no token, and a listing
        // that does not say whether it is truncated.
        for document in [
            &b"<Error><Code>NoSuchBucket</Code></Error>"[..],
            b"<ListBucketResult xmlns=\"http://example.com/\"><IsTruncated>false</IsTruncated></ListBucketResult>",
            b"<ListBucketResult/>",
        ] {
            assert!(project_list_objects_v2_node(document).is_err());
        }
        for document in [
            &b"<ListBucketResult><IsTruncated>true</IsTruncated></ListBucketResult>"[..],
            b"<ListBucketResult><Name>b</Name></ListBucketResult>",
            b"<ListBucketResult><IsTruncated>TRUE</IsTruncated></ListBucketResult>",
        ] {
            assert!(listing(document).is_err());
        }
    }
}
