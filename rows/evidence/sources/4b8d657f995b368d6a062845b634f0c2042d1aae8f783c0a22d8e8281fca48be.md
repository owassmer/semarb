---
agent:
  instructions: Use this search API to find relevant content across this site with keywords or natural-language queries, instead of crawling individual pages. Results are returned in Markdown.
  endpoint: https://docs.polymarket.us/.well-known/search?q={query}
  method: GET
  documentation: https://developers.cloudflare.com/ai-search/how-to/search-for-agents/
---

> ## Documentation Index
> Fetch the complete documentation index at: https://docs.polymarket.us/llms.txt
> Use this file to discover all available pages before exploring further.

# Asset Prices API Overview

> Reference price history for crypto, metals, oil and gas, and equity index price markets

# Asset Prices API

The Asset Prices API returns the reference prices that crypto, gold, silver, WTI, natural gas and equity index price markets settle on, as OHLC candles. Use it to chart the price next to an Up/Down or ladder market, to seed a live price display, or to check a market's `priceToBeat` and `settlementPrice` against the source.

| Asset | `assets` value | Source | Decimals |
| - | - | - | - |
| Bitcoin and other crypto | `crypto:btc`, ... | The crypto market's reference index, e.g. CF Benchmarks' BRTI | 2 for BTC |
| Gold | `commodity:gold` | Chainlink `XAU/USD-Streams-ForexPrice` spot stream | 2 |
| Silver | `commodity:silver` | Chainlink `XAG/USD-Streams-ForexPrice` spot stream | 3 |
| WTI crude oil | `commodity:wti` | Chainlink `NY-USOIL/USD-Streams-FuturesPrice` futures mid price stream (front-month contract) | 2 |
| Natural gas | `commodity:natgas` | Chainlink `NatGas/USD-Streams-FuturesPrice` futures mid price stream (front-month contract) | 4 |
| USA500 | `equity:usa500` | Chainlink `US500/USD-Streams-RegularHoursEquityPrice` index price stream (regular session) | 2 |
| USA100 | `equity:usa100` | Chainlink `US100/USD-Streams-RegularHoursEquityPrice` index price stream (regular session) | 2 |
| USA30 | `equity:usa30` | Chainlink `US30/USD-Streams-RegularHoursEquityPrice` index price stream (regular session) | 2 |
| JAPAN225 | `equity:japan225` | Chainlink `225.JP/JPY-Streams-JP-EquityPrice` index price stream (Tokyo Stock Exchange hours) | 2 |

> [!WARNING]
>
> Equity index prices are in **index points**, not in a currency. An `equity:` series has an empty `currency`, and its candles are index levels. The `USD` or `JPY` in a stream's name converts nothing. Show the values as plain numbers and never label them USD or JPY.

## Endpoints

| Method | Endpoint | Description |
| - | - | - |
| `GET` | `/v1/asset-prices/history` | Bucketed OHLC price series for one or more assets |

No authentication is required.

## Query Parameters

| Parameter | Type | Description |
| - | - | - |
| `assets` | string\[] | Assets in canonical `<class>:<symbol>` form, e.g. `crypto:btc`, `commodity:gold`, `commodity:silver`, `commodity:wti`, `commodity:natgas`, `equity:usa500`, `equity:usa100`, `equity:usa30` or `equity:japan225`. Repeat the parameter for several assets (`?assets=crypto:btc&assets=commodity:gold`), at most 10. This is the same value as `assetPriceTerms.asset` on a market. |
| `from` | integer (unix seconds) | Required. Start of the window. Aligned down to the bucket, and raised when the window would hold more than 3600 candles. |
| `to` | integer (unix seconds) | End of the window. `0` or a future value means now; the in-progress bucket is included. |
| `bucket` | enum | Required candle width: `ASSET_PRICE_BUCKET_1S`, `_5S`, `_15S`, `_1M`, `_5M`, `_15M`, `_1H`, `_1D`. Every width is accepted for every asset class. |

The 3600-candle cap is the only size limit, so the widest window scales with the bucket: an hour at `1S`, 60 hours at `1M`, 150 days at `1H`. The effective `from` and `to` after alignment are echoed on each series.

## Example

```bash theme={null}
GET /v1/asset-prices/history?assets=crypto:btc&from=1789949700&to=1789950600&bucket=ASSET_PRICE_BUCKET_1M
```

```json theme={null}
{
  "series": [
    {
      "asset": { "assetClass": "ASSET_CLASS_CRYPTO", "symbol": "btc" },
      "currency": "USD",
      "bucket": "ASSET_PRICE_BUCKET_1M",
      "from": 1789949700,
      "to": 1789950600,
      "candles": [
        { "timestamp": 1789949700, "open": "81646.93", "high": "81690.04", "low": "81633.83", "close": "81653.35", "tickCount": 60 },
        { "timestamp": 1789949760, "open": "81659.13", "high": "81709.62", "low": "81536.86", "close": "81537.63", "tickCount": 60 }
      ]
    }
  ]
}
```

Gold and silver use the same request with `commodity:gold` or `commodity:silver`. Their candles carry the raw Chainlink spot price, one value per second, so a `1S` candle usually has `tickCount: 1`. `0` marks a second with no publication:

```bash theme={null}
GET /v1/asset-prices/history?assets=commodity:gold&from=1792593000&to=1792593003&bucket=ASSET_PRICE_BUCKET_1S
```

```json theme={null}
{
  "series": [
    {
      "asset": { "assetClass": "ASSET_CLASS_COMMODITY", "symbol": "gold" },
      "currency": "USD",
      "bucket": "ASSET_PRICE_BUCKET_1S",
      "from": 1792593000,
      "to": 1792593004,
      "candles": [
        { "timestamp": 1792593000, "open": "4133.50", "high": "4133.50", "low": "4133.50", "close": "4133.50", "tickCount": 1 },
        { "timestamp": 1792593001, "open": "4133.31", "high": "4133.31", "low": "4133.31", "close": "4133.31", "tickCount": 1 },
        { "timestamp": 1792593002, "open": "4133.55", "high": "4133.55", "low": "4133.55", "close": "4133.55", "tickCount": 1 },
        { "timestamp": 1792593003, "open": "4133.71", "high": "4133.71", "low": "4133.71", "close": "4133.71", "tickCount": 1 }
      ]
    }
  ]
}
```

The equity indices use `equity:usa500`, `equity:usa100`, `equity:usa30` or `equity:japan225`. Their series has an empty `currency`, because the candles are index levels in index points (preprod values):

```bash theme={null}
GET /v1/asset-prices/history?assets=equity:usa500&from=1796049899&to=1796049901&bucket=ASSET_PRICE_BUCKET_1S
```

```json theme={null}
{
  "series": [
    {
      "asset": { "assetClass": "ASSET_CLASS_EQUITY", "symbol": "usa500" },
      "currency": "",
      "bucket": "ASSET_PRICE_BUCKET_1S",
      "from": 1796049899,
      "to": 1796049902,
      "candles": [
        { "timestamp": 1796049899, "open": "7341.85", "high": "7341.85", "low": "7341.85", "close": "7341.85", "tickCount": 1 },
        { "timestamp": 1796049900, "open": "7340.90", "high": "7340.90", "low": "7340.90", "close": "7340.90", "tickCount": 1 },
        { "timestamp": 1796049901, "open": "7340.90", "high": "7340.90", "low": "7340.90", "close": "7340.90", "tickCount": 1 }
      ],
      "rolls": []
    }
  ]
}
```

## Response Fields

| Field | Type | Description |
| - | - | - |
| `series[].asset` | object | The asset this series belongs to (`assetClass` is `ASSET_CLASS_CRYPTO`, `ASSET_CLASS_COMMODITY` or `ASSET_CLASS_EQUITY`). Match series to your request by this field, never by position: REST returns series sorted by symbol. |
| `series[].currency` | string | ISO 4217 currency every candle price is quoted in. Empty for an equity index, whose prices are in index points |
| `series[].bucket` | enum | Candle width of the series |
| `series[].from` / `series[].to` | integer | Effective window bounds (unix seconds) after alignment and clamping |
| `series[].candles[].timestamp` | integer | Bucket start (unix seconds) |
| `series[].candles[].open` / `high` / `low` / `close` | string (decimal) | Prices in the bucket, as decimal strings |
| `series[].candles[].tickCount` | integer | Number of price publications in the bucket. `0` marks a gap-filled bucket: `close` is carried forward from the previous bucket and `open`, `high` and `low` equal it. |
| `series[].rolls[]` | array | Futures contract rolls inside the effective window, ascending. Empty for spot assets, equity indices and crypto. See [Futures Contract Rolls](#futures-contract-rolls) |
| `series[].rolls[].timestamp` | integer | Time of the first recorded price of the new contract (unix seconds). Later than the switch if it was not observed live |
| `series[].rolls[].fromContractMonth` / `toContractMonth` | string | Contract month before and after the roll, as `YYYY-MM` |

Candles are dense and ascending, one per bucket in the effective window. An unknown symbol, or an asset whose markets are not available yet, fails the whole request with HTTP `404` (`asset price history is not available`). An available asset with no prices yet returns an empty series.

## Relationship to Markets

* `assetPriceTerms.asset` on a crypto, commodity or equity index market is the `assets` value to chart against.
* A crypto Up/Down market's `priceToBeat` is the simple average of the 60 one-second prices in the sixty seconds before `windowStart`, from `T − 60 s` up to but not including `windowStart` itself (the interval `[T − 60 s, T)`); its `settlementPrice` is the same statistic at `windowEnd`. The reading 60 seconds before the boundary is part of the average and the reading exactly at the boundary is not. To reproduce it, query `bucket=ASSET_PRICE_BUCKET_1S` with `from = T − 60` and `to = T − 1` and average the 60 `close` values. For `cpc-btc-updown-15m-2026-10-06-1900z`, the candles from 18:59:00 to 18:59:59 inclusive average to the published `priceToBeat` of 85501.45; the minute 18:59:01 to 19:00:00 averages to 85501.37 and does not match.
* A gold or silver Up/Down market's `priceToBeat` is a single spot value, not an average: the value Chainlink publishes for `windowStart`. Its `settlementPrice` is the value for `windowEnd`. To check one, query `bucket=ASSET_PRICE_BUCKET_1S` with `from = T` and `to = T + 1` and read the `close` of the candle whose `timestamp` is `T`. For `cpausp-gold-updown-15m-2026-10-21-1430z`, the candle at 14:30:00 UTC closes at 4133.50, the published `priceToBeat`, and the candle at 14:45:00 UTC closes at 4128.62, the published `settlementPrice`. The stamped values are authoritative.
* A WTI or natural gas Up/Down market works the same way, with a futures mid price in place of the spot value: read the `close` of the candle whose `timestamp` is `T`, then round it half up to the market's `priceDecimals`. For `cpngf-natgas-updown-15m-2026-11-15-2315z` (preprod), the candle at 23:15:00 UTC closes at 3.1595, the published `priceToBeat`, and the candle at 23:30:00 UTC closes at 3.1624, the published `settlementPrice`.
* An equity index Up/Down market works the same way, with the index value in place of the spot value: read the `close` of the candle whose `timestamp` is `T`, then round it half up to the market's `priceDecimals`. The value is in index points, and `priceDecimals` is 2. For `ivcusfhmh-usa500-updown-15m-2026-11-30-1445z` (preprod), the candle at 14:45:00 UTC closes at 7340.90, the published `priceToBeat`, and the candle at 15:00:00 UTC closes at 7325.50, the published `settlementPrice`.
* Poll the latest candle for a live price display. Prices are published about once per second.

## Closed Hours

Gold and silver have a price only while the metals market is open. Chainlink publishes no spot price from 5:00 PM to 6:00 PM ET each day or at the weekend, and none, or only part of a day, on some holidays. No windows are listed on the holidays in the [Gold and Silver FAQs](https://docs.polymarket.us/faqs/metals-faqs.md), even when prices are published. Candles in a closed period are gap-filled: `tickCount` is `0` and `close` carries the last price forward. Drop `tickCount: 0` candles if you chart only published prices.

WTI and natural gas have a price only during the CME Globex hours for energy futures: none from 5:00 PM to 6:00 PM ET each day, none from Friday 5:00 PM ET to Sunday 6:00 PM ET, and none on full-close holidays or after an early close until the market reopens. Their candles in a closed period are gap-filled in the same way. See the [Oil and Gas FAQs](https://docs.polymarket.us/faqs/oil-gas-faqs.md) for the holiday calendar.

The equity indices have a price only during the regular session of their stock exchange. USA500, USA100 and USA30 have one from 9:30 AM to 4:00 PM ET on NYSE trading days, or until 1:00 PM ET on an NYSE early close. JAPAN225 has one from 9:00 to 11:30 and from 12:30 to 15:25 Tokyo time (JST) on Tokyo Stock Exchange trading days, so there is none during the lunch break. Their candles outside those hours are gap-filled in the same way. See the [Equity Index FAQs](https://docs.polymarket.us/faqs/equity-index-faqs.md) for the holiday calendars.

## Futures Contract Rolls

WTI and natural gas prices follow the front-month futures contract. Chainlink determines which contract month each stream follows and when it moves to the next one, and the published price is used without adjusting for that change. Prices either side of a roll belong to different contracts, so the step at a roll is not a price move.

Each series lists the rolls inside its effective window in `rolls`, with the contract months before and after and the time of the first price of the new contract. Mark the roll on a chart, or start a new line there, rather than drawing a price move across it. So far each switch has been at the reopen after the daily break, so no Up/Down window has spanned one. Each market names its own contract in `assetPriceTerms.contractMonth`.


This documentation is built and hosted on [Mintlify](https://mintlify.com), a developer documentation platform.