> ## Documentation Index
> Fetch the complete documentation index at: https://docs.polymarket.us/llms.txt
> Use this file to discover all available pages before exploring further.

# Market Data Streaming

> Real-time market data streaming via gRPC with Python

Subscribe to real-time market data updates including order book depth, instrument states, and trade statistics using Python and gRPC.

> [!NOTE]
>
> **No Participant ID Required**
>
> This streaming endpoint only requires Auth0 JWT authentication with `read:marketdata` scope. You do not need to provide the `x-participant-id` header or complete KYC onboarding to access market data streams.

## Service Definition

**Service:** `polymarket.v1.MarketDataSubscriptionAPI`

The service provides two streaming methods.

| Method | Use it for |
| - | - |
| [`CreateMarketDataSubscription`](#createmarketdatasubscription) | A fixed list of symbols, or all instruments with new listings picked up automatically (excluding combos) |
| [`BiDirectionalStreamMarketData`](#bidirectionalstreammarketdata) | Adding and removing symbols on an open stream without reconnecting |

Both methods use the [shared message reference](#shared-message-reference) for update fields, book entries, price and quantity encoding, statistics, and instrument states.

```protobuf theme={null}
service MarketDataSubscriptionAPI {
    // Server-side streaming - named symbols or all instruments
    rpc CreateMarketDataSubscription(CreateMarketDataSubscriptionRequest)
        returns (stream CreateMarketDataSubscriptionResponse);

    // Bidirectional streaming - dynamically add/remove symbols
    rpc BiDirectionalStreamMarketData(stream BiDirectionalStreamMarketDataRequest)
        returns (stream BiDirectionalStreamMarketDataResponse);
}
```

## CreateMarketDataSubscription

Use `CreateMarketDataSubscription` for a fixed list of named symbols or an all-instrument subscription. All-instrument subscriptions follow new listings while the stream stays open; combos are excluded.

### Request Parameters

#### CreateMarketDataSubscriptionRequest

| Field | Type | Required | Description |
| - | - | - | - |
| `symbols` | `list[str]` | No | List of symbols to subscribe to. `[]` or `["*"]` subscribes to all instruments except combos and picks up new listings while the stream is open. |
| `unaggregated` | `bool` | No | If `True`, receive raw order book. If `False` (default), receive aggregated book by price level. |
| `depth` | `int` | No | Number of price levels to include on each side of the book. `0` (default) includes every level. |
| `snapshot_only` | `bool` | No | If `True`, receive only initial snapshot then close stream. If `False` (default), receive continuous updates. |
| `ignore_not_found` | `bool` | No | If `True`, symbols that do not exist are left out and the stream serves the rest. If `False` (default), an unknown symbol ends the stream with `NOT_FOUND`. |

> [!WARNING]
>
> **Symbol Limit**: A request can name at most **50,000** symbols; a longer list fails with `INVALID_ARGUMENT` (`at most 50000 symbols per subscription`). Every extra `CreateMarketDataSubscription` stream counts against your firm's concurrent-stream limit. For how many streams to open and when to use `symbols=[]`, see [Streaming Best Practices](https://docs.polymarket.us/streaming-endpoints/streaming-best-practices.md#market-data-streams).

#### Example Request

```python theme={null}
from polymarket.v1 import marketdatasubscription_pb2

# Subscribe to specific symbols
request = marketdatasubscription_pb2.CreateMarketDataSubscriptionRequest(
    symbols=["tec-nfl-sbw-2026-02-08-kc", "tec-nfl-sbw-2026-02-08-phi"],
    unaggregated=False,
    depth=10,
    snapshot_only=False
)

# Subscribe to all symbols
request = marketdatasubscription_pb2.CreateMarketDataSubscriptionRequest(
    symbols=[],  # Empty = all symbols
    depth=10
)
```

### Subscription behavior

* **New listings:** All-instrument subscriptions (`symbols=[]` or `["*"]`) automatically pick up newly listed instruments while open, so there is no need to unsubscribe and resubscribe. Combos remain excluded.
* **Opening snapshots:** Snapshots arrive per symbol. Live updates for one symbol can arrive before the opening snapshot for another. Track initialization separately for each symbol rather than waiting for every opening snapshot before processing updates.
* **Slow readers:** If your client reads more slowly than updates arrive, it receives the latest book for each symbol when it catches up, and the intermediate updates for that symbol are skipped. If a server send on `CreateMarketDataSubscription` remains blocked by client flow control for five minutes, the stream closes with `UNAVAILABLE`. This five-minute rule does not apply to `BiDirectionalStreamMarketData`. Keep the receive loop running. After a disconnect, reconnect and create a new subscription.
* **Unknown symbols:** By default, a request containing an unknown symbol ends with `NOT_FOUND`, even if books for valid symbols arrive first. Handle the status code rather than matching error-message text. Set `ignore_not_found` to leave unknown symbols out and keep the stream open for the rest.

### Response Messages

The stream returns `CreateMarketDataSubscriptionResponse` messages with two possible event types:

#### 1. Heartbeat Messages

Keep-alive messages to confirm connection is active. The server sends one every 30 seconds, whether or not updates are flowing.

```python theme={null}
if response.HasField('heartbeat'):
    print(f"[{datetime.now().strftime('%H:%M:%S')}] Heartbeat received")
```

> [!NOTE]
>
> If you stop receiving heartbeats, the connection may be stale. Consider reconnecting.

#### 2. Market Data Updates

Real-time market data changes. See the [shared message reference](#shared-message-reference) for update fields, book entries and statistics.

```python theme={null}
if response.HasField('update'):
    update = response.update
    print(f"Symbol: {update.symbol}")
    print(f"State: {update.state}")
    print(f"Bids: {len(update.bids)}")
    print(f"Offers: {len(update.offers)}")
```

### Complete Example (from stream.py)

This example matches the implementation from the Python examples repository:

```python theme={null}
import grpc
import requests
from datetime import datetime, timedelta
from typing import Optional
from polymarket.v1 import marketdatasubscription_pb2
from polymarket.v1 import marketdatasubscription_pb2_grpc
from polymarket.v1 import refdata_pb2


class PolymarketStreamer:
    def __init__(self, base_url: str = "https://rest.preprod.polymarketexchange.com",
                 grpc_server: str = "grpc-api.preprod.polymarketexchange.com:443"):
        self.base_url = base_url
        self.grpc_server = grpc_server
        self.access_token: Optional[str] = None
        self.refresh_token: Optional[str] = None
        self.access_expiration: Optional[datetime] = None
        self.price_scales: dict = {}  # symbol -> price_scale cache

    def get_price_scale(self, symbol: str) -> int:
        """Get price_scale for symbol from cache. Populate via list_instruments API."""
        # WARNING: Replace this with actual API lookup. Do not rely on default.
        return self.price_scales.get(symbol, 1000)

    def login(self, auth0_domain: str, client_id: str, private_key_path: str, audience: str) -> dict:
        """Authenticate using Private Key JWT and store the access token."""
        import jwt
        import uuid
        from cryptography.hazmat.primitives import serialization

        # Load private key
        with open(private_key_path, 'rb') as f:
            private_key = serialization.load_pem_private_key(f.read(), password=None)

        # Create JWT assertion
        now = int(datetime.now().timestamp())
        claims = {
            "iss": client_id,
            "sub": client_id,
            "aud": f"https://{auth0_domain}/oauth/token",
            "iat": now,
            "exp": now + 300,
            "jti": str(uuid.uuid4()),
        }
        assertion = jwt.encode(claims, private_key, algorithm="RS256")

        # Exchange for access token
        response = requests.post(
            f"https://{auth0_domain}/oauth/token",
            json={
                "client_id": client_id,
                "client_assertion_type": "urn:ietf:params:oauth:client-assertion-type:jwt-bearer",
                "client_assertion": assertion,
                "audience": audience,
                "grant_type": "client_credentials"
            }
        )
        response.raise_for_status()

        token_data = response.json()
        self.access_token = token_data["access_token"]
        # Refresh 30 seconds before expires_in (86400 seconds / 24 hours)
        expires_in = token_data.get("expires_in", 86400)
        self.access_expiration = datetime.now() + timedelta(seconds=expires_in - 30)

        return token_data

    def stream_market_data(self, symbols: list, unaggregated: bool = False,
                          depth: int = 10, snapshot_only: bool = False):
        """Stream market data for the given symbols using gRPC."""
        if not self.access_token:
            raise ValueError("Not authenticated. Please login first.")

        # Create credentials
        credentials = grpc.ssl_channel_credentials()

        # Create channel
        channel = grpc.secure_channel(self.grpc_server, credentials)

        # Create stub
        stub = marketdatasubscription_pb2_grpc.MarketDataSubscriptionAPIStub(channel)

        # Create request
        request = marketdatasubscription_pb2.CreateMarketDataSubscriptionRequest(
            symbols=symbols,
            unaggregated=unaggregated,
            depth=depth,
            snapshot_only=snapshot_only
        )

        # Set up metadata with authorization
        metadata = [
            ('authorization', f'Bearer {self.access_token}')
        ]

        try:
            print(f"Starting market data stream for symbols: {symbols}")
            print(f"Parameters: unaggregated={unaggregated}, depth={depth}, snapshot_only={snapshot_only}")
            print("-" * 60)

            # Start streaming
            response_stream = stub.CreateMarketDataSubscription(request, metadata=metadata)

            for response in response_stream:
                self._process_market_data_response(response)

        except grpc.RpcError as e:
            print(f"gRPC error: {e.code()} - {e.details()}")
            raise
        except KeyboardInterrupt:
            print("\nStream interrupted by user")
        finally:
            channel.close()

    def _process_market_data_response(self, response):
        """Process and display market data response."""
        if response.HasField('heartbeat'):
            print(f"[{datetime.now().strftime('%H:%M:%S')}] Heartbeat received")

        elif response.HasField('update'):
            update = response.update
            print(f"\n[{datetime.now().strftime('%H:%M:%S')}] Market Update for {update.symbol}")

            # Display instrument state
            state_name = refdata_pb2.InstrumentState.Name(update.state)
            print(f"  State: {state_name}")

            # Most single-leg updates carry price_scale; otherwise use ListInstruments
            if update.HasField('price_scale'):
                price_scale = update.price_scale
            else:
                price_scale = self.get_price_scale(update.symbol)

            # Display order book
            if update.bids:
                print("  Bids:")
                for i, bid in enumerate(update.bids[:5]):  # Show top 5 bids
                    px = bid.px / price_scale  # Convert from price representation
                    qty = bid.qty
                    print(f"    [{i+1}] ${px:.4f} x {qty}")

            if update.offers:
                print("  Offers:")
                for i, offer in enumerate(update.offers[:5]):  # Show top 5 offers
                    px = offer.px / price_scale # Convert from price representation
                    qty = offer.qty
                    print(f"    [{i+1}] ${px:.4f} x {qty}")

            # Display stats if available
            if update.HasField('stats'):
                stats = update.stats
                print("  Stats:")
                if stats.HasField('last_trade_px'):
                    last_px = stats.last_trade_px / price_scale
                    print(f"    Last Trade: ${last_px:.4f}")
                if stats.HasField('open_px'):
                    open_px = stats.open_px / price_scale
                    print(f"    Open: ${open_px:.4f}")
                if stats.HasField('high_px'):
                    high_px = stats.high_px / price_scale
                    print(f"    High: ${high_px:.4f}")
                if stats.HasField('low_px'):
                    low_px = stats.low_px / price_scale
                    print(f"    Low: ${low_px:.4f}")
                if stats.HasField('shares_traded'):
                    print(f"    Shares Traded: {stats.shares_traded}")
                if stats.HasField('open_interest'):
                    print(f"    Open Interest: {stats.open_interest}")

            print("-" * 60)


# Usage
if __name__ == "__main__":
    streamer = PolymarketStreamer()

    # Login using Private Key JWT
    streamer.login(
        auth0_domain="pmx-preprod.us.auth0.com",
        client_id="your_client_id",
        private_key_path="private_key.pem",
        audience="https://api.preprod.polymarketexchange.com"
    )

    # Stream market data
    streamer.stream_market_data(
        symbols=["tec-nfl-sbw-2026-02-08-kc"],
        depth=10
    )
```

***

## BiDirectionalStreamMarketData

Use `BiDirectionalStreamMarketData` to add and remove symbols during the subscription lifetime without reconnecting. Set subscription options on the first subscribe request. Later subscribe and unsubscribe commands manage the active symbols, and the stream returns acknowledgments or subscription errors.

Book updates use the same `MarketDataUpdate` fields described in the [shared message reference](#shared-message-reference).

### Request Messages

Send `BiDirectionalStreamMarketDataRequest` messages to manage your subscription:

```protobuf theme={null}
message BiDirectionalStreamMarketDataRequest {
    oneof command {
        SubscribeCommand subscribe = 1;     // Add symbols
        UnsubscribeCommand unsubscribe = 2; // Remove symbols
        KeepAliveCommand keepalive = 7;     // Application-level keepalive (no-op)
    }
    bool unaggregated = 3;  // Options (read from first request only)
    int32 depth = 4;
    bool snapshot_only = 5;
    bool slow_consumer_skip_to_head = 6;
}

message SubscribeCommand {
    repeated string symbols = 1;
}

message UnsubscribeCommand {
    repeated string symbols = 1;
}

// Application-level keepalive for BiDirectionalStreamMarketData. Sending one
// puts a client-to-server frame on the wire without modifying subscription
// state; the server returns no response.
message KeepAliveCommand {}
```

### Commands

| Command | Field | Description |
| - | - | - |
| `subscribe` | 1 | Add the listed symbols to the active subscription. |
| `unsubscribe` | 2 | Remove the listed symbols from the active subscription. |
| `keepalive` | 7 | Application-level keepalive. Server handles it as a no-op (no response, no state change). Safe to send any time after the first `SubscribeCommand`. |

> [!WARNING]
>
> **ALB Idle Timeout & Keepalives**
>
> Long-lived bidirectional streams that send no client-to-server traffic for \~1 hour will be terminated with `RST_STREAM` by the AWS Application Load Balancer (idle timeout is **3600 seconds** by default).
>
> To keep an otherwise-quiet stream alive, send a `KeepAliveCommand` every **30–60 minutes**. The server treats it as a no-op: no response, no change to subscription state or symbol list.
>
> This only applies to `BiDirectionalStreamMarketData`. Server-streaming RPCs like `CreateMarketDataSubscription` are not affected.

### Response Messages

The stream returns `BiDirectionalStreamMarketDataResponse` messages with four possible event types:

| Event Type | Description |
| - | - |
| `heartbeat` | Keep-alive message |
| `update` | Market data update (same as server-streaming) |
| `subscription_ack` | Acknowledgment of subscribe/unsubscribe |
| `subscription_error` | Error for subscription operations |

```protobuf theme={null}
message BiDirectionalStreamMarketDataResponse {
    oneof event {
        Heartbeat heartbeat = 1;
        MarketDataUpdate update = 2;
        SubscriptionAck subscription_ack = 3;
        SubscriptionError subscription_error = 4;
    }
}

message SubscriptionAck {
    // Symbols successfully added in this operation.
    // Omitted when the added symbol set is larger than 1000 symbols; use
    // symbols_added_count and symbols_added_truncated to detect that case.
    repeated string symbols_added = 1;
    // Symbols successfully removed in this operation (same 1000-symbol
    // truncation rule, via symbols_removed_count / symbols_removed_truncated).
    repeated string symbols_removed = 2;
    // Current list of all active symbols in this subscription (same
    // truncation rule, via active_symbol_count / active_symbols_truncated).
    repeated string active_symbols = 3;
    // Scale information for added symbols, including explicitly named symbols.
    // Omitted when symbols_added is truncated.
    repeated SymbolScales symbol_scales = 4;
    // Current count of active symbols in this subscription.
    int32 active_symbol_count = 5;
    // True when active_symbols was intentionally omitted because the active
    // symbol set is larger than 1000 symbols.
    bool active_symbols_truncated = 6;
    // Number of symbols successfully added in this operation.
    int32 symbols_added_count = 7;
    // True when symbols_added and symbol_scales were intentionally omitted
    // because the added symbol set is larger than 1000 symbols.
    bool symbols_added_truncated = 8;
    // Number of symbols successfully removed in this operation.
    int32 symbols_removed_count = 9;
    // True when symbols_removed was intentionally omitted because the removed
    // symbol set is larger than 1000 symbols.
    bool symbols_removed_truncated = 10;
}

// Scale information for a symbol.
message SymbolScales {
    string symbol = 1;
    int64 price_scale = 2;      // Price multiplier; raw price / price_scale
    int64 quantity_scale = 3;   // Quantity multiplier; 0 means 1
}

message SubscriptionError {
    string error_code = 1;     // e.g., "INVALID_SYMBOL", "ALREADY_SUBSCRIBED"
    string message = 2;        // Human-readable error message
    repeated string symbols = 3; // Symbols that caused the error
}
```

### Error Codes

These are `subscription_error.error_code` values returned in the bidirectional stream.

| Code | Description |
| - | - |
| `INVALID_COMMAND` | Invalid subscription command. |
| `INVALID_SYMBOL` | The symbol list resolves to empty. |
| `UPSTREAM_UNAVAILABLE` | An unknown symbol causes the whole command to fail; this is not a per-symbol `INVALID_SYMBOL` error. |
| `UNAVAILABLE` | The instrument cache is still loading. |
| `ALREADY_SUBSCRIBED` | One or more symbols are already subscribed. New symbols in the same command are still added. |
| `NOT_SUBSCRIBED` | Trying to unsubscribe from a symbol not in the subscription. |

### Python Example

```python theme={null}
import grpc
import threading
import queue
from polymarket.v1 import marketdatasubscription_pb2
from polymarket.v1 import marketdatasubscription_pb2_grpc


def request_generator(request_queue):
    """Generator that yields requests from a queue."""
    while True:
        try:
            request = request_queue.get(timeout=0.1)
            if request is None:
                break
            yield request
        except queue.Empty:
            continue


def stream_bidi_market_data(stub, access_token):
    """Demonstrate bidirectional market data streaming."""
    request_queue = queue.Queue()

    # Set up metadata with authorization
    metadata = [('authorization', f'Bearer {access_token}')]

    # Start bidirectional stream
    response_stream = stub.BiDirectionalStreamMarketData(
        request_generator(request_queue),
        metadata=metadata
    )

    # Subscribe to initial symbol
    request_queue.put(marketdatasubscription_pb2.BiDirectionalStreamMarketDataRequest(
        subscribe=marketdatasubscription_pb2.SubscribeCommand(
            symbols=["tec-nfl-sbw-2026-02-08-kc"]
        ),
        depth=10
    ))

    # Process responses
    for response in response_stream:
        if response.HasField('subscription_ack'):
            ack = response.subscription_ack
            print(f"Subscription ACK - Active: {list(ack.active_symbols)}")
        elif response.HasField('subscription_error'):
            err = response.subscription_error
            print(f"Error: {err.error_code} - {err.message}")
        elif response.HasField('update'):
            update = response.update
            print(f"Update: {update.symbol} - {len(update.bids)} bids")
        elif response.HasField('heartbeat'):
            print("Heartbeat")

        # Dynamically add another symbol after receiving first update
        # request_queue.put(marketdatasubscription_pb2.BiDirectionalStreamMarketDataRequest(
        #     subscribe=marketdatasubscription_pb2.SubscribeCommand(
        #         symbols=["tec-nfl-sbw-2026-02-08-phi"]
        #     )
        # ))


def keepalive_worker(request_queue, interval_seconds: int = 1800):
    """Periodically push a KeepAliveCommand onto the request queue (every 30 minutes
    by default) so the connection stays inside the AWS ALB idle window."""
    import time
    while True:
        time.sleep(interval_seconds)
        request_queue.put(marketdatasubscription_pb2.BiDirectionalStreamMarketDataRequest(
            keepalive=marketdatasubscription_pb2.KeepAliveCommand()
        ))
```

### Go Example

```go theme={null}
import (
    "context"
    polymarketv1 "github.com/polymarket/client-sample-code/go/gen/polymarket/v1"
)

func streamBidiMarketData(client polymarketv1.MarketDataSubscriptionAPIClient) error {
    ctx := context.Background()
    stream, err := client.BiDirectionalStreamMarketData(ctx)
    if err != nil {
        return err
    }

    // Subscribe to initial symbol
    err = stream.Send(&polymarketv1.BiDirectionalStreamMarketDataRequest{
        Command: &polymarketv1.BiDirectionalStreamMarketDataRequest_Subscribe{
            Subscribe: &polymarketv1.SubscribeCommand{
                Symbols: []string{"tec-nfl-sbw-2026-02-08-kc"},
            },
        },
        Depth: 10,
    })
    if err != nil {
        return err
    }

    // Process responses
    for {
        resp, err := stream.Recv()
        if err != nil {
            return err
        }

        switch {
        case resp.GetSubscriptionAck() != nil:
            ack := resp.GetSubscriptionAck()
            fmt.Printf("ACK - Active: %v\n", ack.ActiveSymbols)
        case resp.GetSubscriptionError() != nil:
            subErr := resp.GetSubscriptionError()
            fmt.Printf("Error: %s - %s\n", subErr.ErrorCode, subErr.Message)
        case resp.GetUpdate() != nil:
            update := resp.GetUpdate()
            fmt.Printf("Update: %s - %d bids\n", update.Symbol, len(update.Bids))

            // Dynamically add another symbol
            // stream.Send(&polymarketv1.BiDirectionalStreamMarketDataRequest{
            //     Command: &polymarketv1.BiDirectionalStreamMarketDataRequest_Subscribe{
            //         Subscribe: &polymarketv1.SubscribeCommand{
            //             Symbols: []string{"tec-nfl-sbw-2026-02-08-phi"},
            //         },
            //     },
            // })
        case resp.GetHeartbeat() != nil:
            fmt.Println("Heartbeat")
        }
    }
}

// Run alongside the receive loop above to keep the stream alive when the
// client is not actively (un)subscribing. Send every 30 minutes (1800s) so
// the connection stays inside the AWS ALB 3600s idle window.
func sendKeepalives(stream polymarketv1.MarketDataSubscriptionAPI_BiDirectionalStreamMarketDataClient) {
    ticker := time.NewTicker(30 * time.Minute)
    defer ticker.Stop()
    for range ticker.C {
        _ = stream.Send(&polymarketv1.BiDirectionalStreamMarketDataRequest{
            Command: &polymarketv1.BiDirectionalStreamMarketDataRequest_Keepalive{
                Keepalive: &polymarketv1.KeepAliveCommand{},
            },
        })
    }
}
```

***

## Shared message reference

Both streaming methods deliver book and statistics updates using `MarketDataUpdate`. Their response envelopes and subscription controls are documented in the method sections above.

### Update Message Structure

#### Fields

| Field | Type | Description |
| - | - | - |
| `symbol` | `str` | Instrument symbol (e.g., "tec-nfl-sbw-2026-02-08-kc") |
| `bids` | `list[BookEntry]` | Bid side of order book (buy orders) |
| `offers` | `list[BookEntry]` | Offer/ask side of order book (sell orders) |
| `state` | `InstrumentState` | Current trading state of instrument (optional) |
| `stats` | `InstrumentStats` | Market statistics (optional) |
| `transact_time` | `Timestamp` | Server timestamp of update |
| `book_hidden` | `bool` | If `True`, order book is hidden |
| `price_scale` | `int64` | Price multiplier: divide the raw price by `price_scale` (optional). On `CreateMarketDataSubscription`, usually present on single-leg updates and never on combos; on `BiDirectionalStreamMarketData`, present for any instrument the server knows and also listed in the subscribe acknowledgment's `symbol_scales`. When absent, use the instrument's `price_scale` from `ListInstruments`. |
| `quantity_scale` | `int64` | Quantity multiplier: divide the raw quantity by `quantity_scale`, treating `0` as `1` (optional). Present under the same conditions as `price_scale`. |

> [!TIP]
>
> **Instrument State Tracking:**
> The `state` field in `MarketDataUpdate` is optional and should not be relied upon for tracking instrument state changes. The preferred approach is to use `ListInstruments` to get and cache the initial state for each instrument, then subscribe to the **instrument state change subscription** for real-time state updates.

#### BookEntry Structure

Each price level in the order book contains:

| Field | Type | Description |
| - | - | - |
| `px` | `int64` | **Price as integer** (divide by price\_scale) |
| `qty` | `int64` | Aggregate quantity at this price level |

> [!WARNING]
>
> **Price Representation:**
> All prices are `int64` values. Divide by the instrument's `price_scale` to get the decimal value.
>
> `price_scale` varies by instrument. Query instrument metadata to get the correct value.
>
> ```python theme={null}
> px = bid.px / price_scale # Convert from price representation
> print(f"${px:.4f}")
> ```

#### InstrumentStats Structure

Market statistics include:

| Field | Type | Description |
| - | - | - |
| `last_trade_px` | `int64` | Last trade price (÷ price\_scale) |
| `last_trade_qty` | `int64` | Quantity of the most recent trade. Populated after any trade executes on the instrument. |
| `open_px` | `int64` | Opening price (÷ price\_scale) |
| `high_px` | `int64` | High price of session (÷ price\_scale) |
| `low_px` | `int64` | Low price of session (÷ price\_scale) |
| `close_px` | `int64` | Closing price (÷ price\_scale) |
| `shares_traded` | `int64` | Total volume traded |
| `open_interest` | `int64` | Current open interest |
| `notional_traded` | `int64` | Total notional value traded |
| `settlement_px` | `int64` | Settlement/resolution price (÷ price\_scale). Only populated when instrument state is `CLOSED`, `TERMINATED`, or `EXPIRED`. |
| `settlement_set_time` | `Timestamp` | Timestamp when the settlement price was set. Only populated when instrument is in a settled state (`CLOSED`, `TERMINATED`, or `EXPIRED`). |
| `settlement_preliminary` | `bool` | If `true`, settlement price may still change (awaiting final approval). If `false`, settlement is final and positions will be resolved at this price. |
| `settlement_price_calculation_method` | `string` | Method used to calculate the settlement price. See below for values. |
| `settlement_price_calculation_text` | `string` | Free-form text describing the outcome that determined the settlement (e.g., "Buffalo Bills win", "Kansas City Chiefs win"). |

> [!NOTE]
>
> Stats fields use protobuf `oneof`, so they may not always be present. Always check with `HasField()` before accessing.
>
> ```python theme={null}
> if update.HasField('stats') and update.stats.HasField('last_trade_px'):
>     last_px = update.stats.last_trade_px / price_scale
> ```

##### Settlement Fields

**Settlement Price Calculation Methods:**

| Value | Description |
| - | - |
| `SETTLEMENT_PRICE_CALCULATION_METHOD_EVENT_TIER_1` | Settlement via event resolution. This is the primary method for Polymarket event markets. |
| Other methods | Used for daily settlement of futures-style products (VWAP-based). These can be ignored for event markets. |

> [!TIP]
>
> For Polymarket event markets, `settlement_price_calculation_method` will be `SETTLEMENT_PRICE_CALCULATION_METHOD_EVENT_TIER_1`. If you see a different method, you can treat it as a daily mark rather than final resolution.

**Example: Settled Market (YES wins)**

```json theme={null}
{
  "symbol": "aec-nfl-buf-kc-2026-01-26",
  "state": "INSTRUMENT_STATE_EXPIRED",
  "stats": {
    "settlement_px": 1000,
    "settlement_set_time": "2026-01-27T03:42:11Z",
    "settlement_preliminary": false,
    "settlement_price_calculation_method": "SETTLEMENT_PRICE_CALCULATION_METHOD_EVENT_TIER_1",
    "settlement_price_calculation_text": "Buffalo Bills win"
  }
}
```

In this example, `settlement_px = 1000` with a `price_scale` of 1000 equals \$1.00 (YES won, Buffalo won the game).

**Example: Settled Market (NO wins)**

```json theme={null}
{
  "symbol": "aec-nfl-buf-kc-2026-01-26",
  "state": "INSTRUMENT_STATE_EXPIRED",
  "stats": {
    "settlement_px": 0,
    "settlement_preliminary": false,
    "settlement_price_calculation_method": "SETTLEMENT_PRICE_CALCULATION_METHOD_EVENT_TIER_1",
    "settlement_price_calculation_text": "Kansas City Chiefs win"
  }
}
```

In this example, `settlement_px = 0` equals \$0.00 (NO won, Kansas City won so Buffalo did not win).

### Instrument States

> [!TIP]
>
> **Preferred approach:** Use `ListInstruments` to get and cache the initial state for each instrument, then subscribe to the instrument state change stream for ongoing state updates. The `state` field on `MarketDataUpdate` is now optional.

#### Primary State Flow

| State                                               | Value | Description |
| - | - | - |
| `INSTRUMENT_STATE_PENDING` | 8 | Initial state for a newly created instrument which has not yet begun trading. |
| `INSTRUMENT_STATE_OPEN` | 1 | In this state, the instrument is open for continuous order entry and matching. |
| `INSTRUMENT_STATE_CLOSED` | 0 | In this state, orders can not be entered, modified, or canceled, and no matching occurs. Any existing Day orders will be expired. |
| `INSTRUMENT_STATE_EXPIRED` | 4 | An instrument moves to this state when its Expiration Date/Time is reached. In this state, any resting orders are expired and no new orders can be entered. |
| `INSTRUMENT_STATE_TERMINATED` | 5 | When an instrument's Termination Date is reached, the order book is removed from the matching engine, orders are canceled, and positions are closed. Historical data will still remain in Polymarket US ledgers. |

#### Exception States

| State                                               | Value | Description |
| - | - | - |
| `INSTRUMENT_STATE_SUSPENDED` | 3 | Orders can be canceled but no matching occurs, and no order entry or modification is allowed. |
| `INSTRUMENT_STATE_HALTED` | 6 | This state is similar to SUSPENDED, with the exception that orders cannot be canceled. |

#### Other Possible States

| State                                               | Value | Description |
| - | - | - |
| `INSTRUMENT_STATE_PREOPEN` | 2 | Orders can be entered and modified, but no matching occurs. When the instrument transitions to an OPEN state, the orders entered during PREOPEN will match at a single opening price that is automatically determined by an algorithm that is designed to maximize the volume traded at the open. |
| `INSTRUMENT_STATE_MATCH_AND_CLOSE_AUCTION` | 7 | This state is similar to PREOPEN, with the exception that matching will occur upon the transition of this state to any other state. This state is useful if you want matching to occur at the end of the state, but you don't want the instrument to be open after. |

```python theme={null}
from polymarket.v1 import refdata_pb2

# Get state name
state_name = refdata_pb2.InstrumentState.Name(update.state)
print(f"State: {state_name}")
```

## Next Steps

> [card] [Order Streaming](https://docs.polymarket.us/streaming-endpoints/order-stream.md)
>
> Subscribe to order execution updates

> [card] [Proto Reference](https://docs.polymarket.us/streaming-endpoints/proto-reference.md)
>
> Detailed protocol buffer reference

> [card] [Error Handling](https://docs.polymarket.us/streaming-endpoints/error-handling.md)
>
> Handle errors and reconnections


This documentation is built and hosted on [Mintlify](https://mintlify.com), a developer documentation platform.