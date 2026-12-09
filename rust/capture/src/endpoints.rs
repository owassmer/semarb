//! Where each channel's connection goes: the server the catalog states the channel is served at,
//! by the publisher's own documents, and among several the one the run names.
//!
//! A channel served at one server goes there. A channel served at several goes to the one the run
//! names for the channel itself, or else to the one host the run names for the channel's origin
//! among the channel's servers (an origin's operations served at several hosts of one exchange
//! instance, all to the host the run prefers; an origin names one host for each transport it
//! serves at different hosts, as Kalshi's REST host and its socket host differ), and opens no
//! connection where the run names none. A channel served nowhere, or by a transport the custodian
//! has no owner for, opens no connection, so every right to send on it is withheld. A name that
//! picks out no server, and two names that each pick out a server of one channel, are refused
//! before the run opens anything.

use std::collections::BTreeMap;
use std::fmt;

use codec::rows_description::{ChannelMeta, Server};
use codec::transport;

use crate::acts::{ChannelEndpoints, Endpoint};

/// How a run's names for servers pick out no one server.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NotServed {
    /// A name the run gives a channel's server that names no one server the catalog states the
    /// channel is served at: none of them, or several (a host alone, where the servers share it).
    Channel { channel: String, host: String },
    /// A host the run names for an origin at which none of the origin's channels is served.
    Origin { origin: String, host: String },
    /// Two hosts the run names for a channel's origin that each pick out one of the channel's
    /// servers, so the run names no one of them for it.
    Ambiguous {
        channel: String,
        hosts: (String, String),
    },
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
            NotServed::Ambiguous {
                channel,
                hosts: (first, second),
            } => write!(
                f,
                "{first} and {second} each name a server of the channel {channel}; name its server \
                 for the channel itself"
            ),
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

/// Whether a server is the one a run names: by its host, or, where the name ends in a port, by its
/// host and that port, as for a gateway's sockets on one host.
fn is_named(server: &Server, name: &str) -> bool {
    match name.rsplit_once(':') {
        Some((host, port)) if port == server.port.to_string() => server.host == host,
        Some(_) | None => server.host == name,
    }
}

/// Where each of the catalog's channels is served, as its servers state it, with the run's names
/// for the channels served at several: the server named for the channel itself, by the channel,
/// or else the one of the hosts named for its origin, by the origin, that is among its servers. A
/// name that picks out no server, and two hosts of an origin that each pick out a server of one
/// channel, are refused.
pub fn served(
    channels: &[ChannelMeta],
    named: &BTreeMap<String, String>,
    hosts: &BTreeMap<String, Vec<String>>,
) -> Result<ChannelEndpoints, NotServed> {
    for (channel, host) in named {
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
    let mut at: BTreeMap<(String, String), Endpoint> = BTreeMap::new();
    for meta in channels {
        let Some(origin) = &meta.origin else {
            continue;
        };
        let server = match (meta.servers.as_slice(), named.get(&meta.channel)) {
            ([], _) => continue,
            ([only], _) => only,
            (several, Some(host)) => match several.iter().find(|server| is_named(server, host)) {
                Some(server) => server,
                None => continue,
            },
            (several, None) => {
                let picks: Vec<(&String, &Server)> = hosts
                    .get(origin)
                    .into_iter()
                    .flatten()
                    .filter_map(|host| {
                        several
                            .iter()
                            .find(|server| is_named(server, host))
                            .map(|server| (host, server))
                    })
                    .collect();
                match picks.as_slice() {
                    [] => continue,
                    [(_, server)] => *server,
                    [(first, _), (second, _), ..] => {
                        return Err(NotServed::Ambiguous {
                            channel: meta.channel.clone(),
                            hosts: ((*first).clone(), (*second).clone()),
                        })
                    }
                }
            }
        };
        if let Some(endpoint) = endpoint(server) {
            at.insert((origin.clone(), meta.channel.clone()), endpoint);
        }
    }
    Ok(Box::new(move |origin, channel| {
        at.get(&(origin.to_owned(), channel.to_owned())).cloned()
    }))
}
