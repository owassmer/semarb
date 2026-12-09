//! Where each channel's connection goes: the server the catalog states the channel is served at,
//! by the publisher's own documents, and among several the one the run names.
//!
//! A channel served at one server goes there. A channel served at several goes to the one the run
//! names among them, and opens no connection where the run names none. A channel served nowhere,
//! or by a transport the custodian has no owner for, opens no connection, so every right to send
//! on it is withheld. A name for a server the catalog does not state the channel is served at is
//! refused before the run opens anything.

use std::collections::BTreeMap;
use std::fmt;

use codec::rows_description::{ChannelMeta, Server};
use codec::transport;

use crate::acts::{ChannelEndpoints, Endpoint};

/// A server the run names for a channel that the catalog does not state is served there.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NotServed {
    pub channel: String,
    pub host: String,
}

impl fmt::Display for NotServed {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "the catalog states no server {} for the channel {}",
            self.host, self.channel
        )
    }
}

impl std::error::Error for NotServed {}

/// The endpoint a server gives a connection, where the custodian has an owner for its transport:
/// the server's host and port, connected to; its host, as the name its certificate is verified for
/// and, with the port where it is not the scheme's default, as the host the requests name; and for
/// a WebSocket, its base path and query as the upgrade's target.
fn endpoint(server: &Server) -> Option<Endpoint> {
    let connect = format!("{}:{}", server.host, server.port);
    let default = matches!(
        (server.scheme.as_str(), server.port),
        ("https" | "wss", 443)
    );
    let host = if default {
        server.host.clone()
    } else {
        connect.clone()
    };
    if server.transport == transport::http1::TRANSPORT {
        Some(Endpoint::Http {
            connect,
            server_name: server.host.clone(),
            host,
        })
    } else if server.transport == transport::ws::TRANSPORT {
        let path = if server.base_path.is_empty() {
            "/"
        } else {
            server.base_path.as_str()
        };
        let target = match &server.query {
            Some(query) => format!("{path}?{query}"),
            None => path.to_owned(),
        };
        Some(Endpoint::Ws {
            connect,
            server_name: server.host.clone(),
            host,
            target,
        })
    } else if server.transport == transport::ntp::TRANSPORT {
        Some(Endpoint::Ntp { connect })
    } else {
        None
    }
}

/// Where each of the catalog's channels is served, as its servers state it, with the run's names
/// for the channels served at several: the host it connects to, by the channel. A name for a server
/// the catalog does not state the channel is served at is refused.
pub fn served(
    channels: &[ChannelMeta],
    named: &BTreeMap<String, String>,
) -> Result<ChannelEndpoints, NotServed> {
    for (channel, host) in named {
        let stated = channels.iter().any(|meta| {
            meta.channel == *channel && meta.servers.iter().any(|server| server.host == *host)
        });
        if !stated {
            return Err(NotServed {
                channel: channel.clone(),
                host: host.clone(),
            });
        }
    }
    let mut at: BTreeMap<(String, String), Endpoint> = BTreeMap::new();
    for meta in channels {
        let Some(origin) = &meta.origin else {
            continue;
        };
        let server = match (meta.servers.as_slice(), named.get(&meta.channel)) {
            ([], _) | ([_, _, ..], None) => continue,
            ([only], _) => only,
            (several, Some(host)) => match several.iter().find(|server| server.host == *host) {
                Some(server) => server,
                None => continue,
            },
        };
        if let Some(endpoint) = endpoint(server) {
            at.insert((origin.clone(), meta.channel.clone()), endpoint);
        }
    }
    Ok(Box::new(move |origin, channel| {
        at.get(&(origin.to_owned(), channel.to_owned())).cloned()
    }))
}
