//! The connections a run opens: for each channel, at the servers the catalog states the channel is
//! served at, by the publisher's own documents, those the run names, each connection with its
//! ordinal among the run's connections to its server on the channel.
//!
//! A channel the run names servers for opens a connection for each name, in order: two servers
//! named give two connections, one to each, which take two paths; one server named twice gives
//! two connections to it, ordinals 0 and 1, each its own subscription. A channel the run names no
//! server for opens its sole server, or each server among several that the run names for their
//! origin. An origin can name a host with its scheme and port to select a service on a shared
//! host. A channel served nowhere or by a transport the custodian has no owner for opens no
//! connection. Each configured name must identify a published server at its stated scope.
//!
//! A connection's server is named by the host and port it connects to, so the four sockets of a
//! gateway on one host are four servers.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use codec::rows_description::{ChannelMeta, Server};
use codec::transport;

use crate::acts::Endpoint;

/// One connection a run opens, to a channel of an origin's: the server it goes to, by the host and
/// port it connects to; its ordinal among the run's connections to that server on the channel,
/// from 0; and where its transport connects.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Served {
    pub origin: String,
    pub channel: String,
    pub server: String,
    pub ordinal: u64,
    pub endpoint: Endpoint,
}

/// How a run's names for servers pick out no one server.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NotServed {
    /// A name the run gives a channel's server that names no one server the catalog states the
    /// channel is served at: none of them, or several (a host alone, where the servers share it).
    Channel { channel: String, host: String },
    /// A host the run names for an origin at which none of the origin's channels is served.
    Origin { origin: String, host: String },
}

impl fmt::Display for NotServed {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NotServed::Channel { channel, host } => write!(
                f,
                "{host} names no one of the servers the catalog states for the channel {channel}"
            ),
            NotServed::Origin { origin, host } => {
                write!(f, "{host} serves none of the channels of {origin}")
            }
        }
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
    } else if server.transport == transport::tws::TRANSPORT {
        Some(Endpoint::Tws { connect })
    } else {
        None
    }
}

/// Whether a server has the named authority and, where stated, the named scheme.
fn is_named(server: &Server, name: &str) -> bool {
    let authority = match name.split_once("://") {
        Some((scheme, authority)) if scheme == server.scheme => authority,
        Some(_) => return false,
        None => name,
    };
    match authority.rsplit_once(':') {
        Some((host, port)) if port == server.port.to_string() => server.host == host,
        Some(_) | None => server.host == authority,
    }
}

/// Choose each server named for this origin once. A preference for another channel of the
/// same origin is irrelevant here. A host on several ports needs the port that names it.
fn preferred<'a>(
    channel: &str,
    servers: &'a [Server],
    hosts: &[String],
) -> Result<Vec<&'a Server>, NotServed> {
    let mut selected: Vec<&Server> = Vec::new();
    for host in hosts {
        let mut matching = servers.iter().filter(|server| is_named(server, host));
        if let Some(server) = matching.next() {
            if matching.next().is_some() {
                return Err(NotServed::Channel {
                    channel: channel.to_owned(),
                    host: host.clone(),
                });
            }
            if !selected.iter().any(|held| std::ptr::eq(*held, server)) {
                selected.push(server);
            }
        }
    }
    Ok(selected)
}

/// The connections a run opens, for each of the catalog's channels, as its servers state them,
/// with the run's names: each server named for the channel itself, by the channel, in order, one
/// connection for each name; or else its one server; or else each of its servers named for its
/// origin.
pub fn served(
    channels: &[ChannelMeta],
    named: &BTreeMap<String, Vec<String>>,
    hosts: &BTreeMap<String, Vec<String>>,
) -> Result<Vec<Served>, NotServed> {
    for (channel, names) in named {
        for host in names {
            // Each flow of the channel states its servers; a name must pick out one of them.
            let one = channels
                .iter()
                .filter(|meta| meta.channel == *channel)
                .all(|meta| {
                    meta.servers
                        .iter()
                        .filter(|server| is_named(server, host))
                        .count()
                        == 1
                });
            let stated = channels.iter().any(|meta| meta.channel == *channel);
            if !(stated && one) {
                return Err(NotServed::Channel {
                    channel: channel.clone(),
                    host: host.clone(),
                });
            }
        }
    }
    for (origin, names) in hosts {
        for host in names {
            let serves = channels
                .iter()
                .filter(|meta| meta.origin.as_deref() == Some(origin.as_str()))
                .any(|meta| meta.servers.iter().any(|server| is_named(server, host)));
            if !serves {
                return Err(NotServed::Origin {
                    origin: origin.clone(),
                    host: host.clone(),
                });
            }
        }
    }
    let mut opened: Vec<Served> = Vec::new();
    let mut seen: BTreeSet<(String, String)> = BTreeSet::new();
    for meta in channels {
        let Some(origin) = &meta.origin else {
            continue;
        };
        // A channel's flows each state its servers: its connections are opened once.
        if !seen.insert((origin.clone(), meta.channel.clone())) {
            continue;
        }
        let chosen: Vec<&Server> = match (meta.servers.as_slice(), named.get(&meta.channel)) {
            ([], _) => continue,
            (servers, Some(names)) => names
                .iter()
                .filter_map(|host| servers.iter().find(|server| is_named(server, host)))
                .collect(),
            ([only], None) => vec![only],
            (several, None) => match hosts.get(origin) {
                Some(names) => preferred(&meta.channel, several, names)?,
                None => continue,
            },
        };
        for server in chosen {
            let Some(endpoint) = endpoint(server) else {
                continue;
            };
            let address = endpoint.connect().to_owned();
            let ordinal = opened
                .iter()
                .filter(|served| {
                    served.origin == *origin
                        && served.channel == meta.channel
                        && served.server == address
                })
                .count();
            opened.push(Served {
                origin: origin.clone(),
                channel: meta.channel.clone(),
                server: address,
                ordinal: u64::try_from(ordinal)
                    .expect("a run opens fewer connections than a word counts"),
                endpoint,
            });
        }
    }
    Ok(opened)
}
