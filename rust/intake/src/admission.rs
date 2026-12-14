//! What the order gate shares with the desk: the protocol the capture verifier frame names,
//! an order's limit mode, and the keeper report of an account's funding evidence. Orders are
//! admitted by capture's gate (`capture::orders::admit`), on current facts, citing the decision
//! that chose them (`view::DecisionRef`).
use codec::order_wire::TimeInForce;

pub const PROTOCOL: &str = "semarb-admission-v1";

mod keeper;
pub use keeper::keeper_receipt;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LimitMode {
    pub time_in_force: TimeInForce,
    pub post_only: bool,
}

impl LimitMode {
    pub const IOC: Self = Self {
        time_in_force: TimeInForce::ImmediateOrCancel,
        post_only: false,
    };
    pub const GTC: Self = Self {
        time_in_force: TimeInForce::GoodTillCanceled,
        post_only: false,
    };
    pub const POST_ONLY: Self = Self {
        post_only: true,
        ..Self::GTC
    };

    pub fn parse(condition: &str) -> Result<Self, &'static str> {
        match condition {
            "limit_ioc" => Ok(Self::IOC),
            "limit_gtc" => Ok(Self::GTC),
            "limit_post_only" => Ok(Self::POST_ONLY),
            _ => Err("unsupported forecast execution condition"),
        }
    }

    pub const fn immediate(self) -> bool {
        matches!(self.time_in_force, TimeInForce::ImmediateOrCancel)
    }
}
