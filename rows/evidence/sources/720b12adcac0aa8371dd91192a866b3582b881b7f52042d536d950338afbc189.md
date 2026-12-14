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

# Get Your Incentive Earnings

> Returns rewards earned by the authenticated caller. Each entry sums all payouts for a single (market, date) pair, where date is in Eastern Time.



## OpenAPI

````yaml /api-reference/oapi-schemas/incentives-schema.json get /v1/incentives/earnings
openapi: 3.0.3
info:
  title: protos/gateway/incentives/v1/incentives.proto
  version: 1.0.0
servers:
  - url: https://api.polymarket.us
    description: Production server
security:
  - X-PM-Access-Key: []
    X-PM-Timestamp: []
    X-PM-Signature: []
tags:
  - name: IncentivesService
paths:
  /v1/incentives/earnings:
    get:
      tags:
        - Incentives
      summary: Get Your Incentive Earnings
      description: >-
        Returns rewards earned by the authenticated caller. Each entry sums all
        payouts for a single (market, date) pair, where date is in Eastern Time.
      operationId: IncentivesService_GetIncentivesEarned
      parameters:
        - name: start_date
          description: >-
            Start date filter (`YYYY-MM-DD`). Defaults to the program launch
            date.
          in: query
          required: false
          schema:
            type: string
        - name: end_date
          description: End date filter (`YYYY-MM-DD`). Omit for through-today.
          in: query
          required: false
          schema:
            type: string
        - name: market_slug
          description: Filter by market slug.
          in: query
          required: false
          schema:
            type: string
        - name: program_type
          description: Filter by program type (e.g. `liquidityProgram`).
          in: query
          required: false
          schema:
            type: string
      responses:
        '200':
          description: Incentive earnings
          content:
            application/json:
              schema:
                $ref: >-
                  #/components/schemas/gateway.incentives.v1.GetIncentivesEarnedResponse
        '400':
          description: Invalid incentives request
          content:
            application/json:
              schema: {}
        '401':
          description: Missing or invalid API key authentication
        '429':
          description: Rate limit exceeded
        '500':
          description: Incentives request failed
          content:
            application/json:
              schema: {}
        '503':
          description: Incentives service temporarily unavailable
          content:
            application/json:
              schema: {}
        '504':
          description: Incentives request timed out
          content:
            application/json:
              schema: {}
components:
  schemas:
    gateway.incentives.v1.GetIncentivesEarnedResponse:
      type: object
      properties:
        rewards:
          type: array
          items:
            $ref: '#/components/schemas/gateway.incentives.v1.UserReward'
    gateway.incentives.v1.UserReward:
      type: object
      properties:
        reward:
          type: number
          format: double
        programType:
          type: string
        marketSlug:
          type: string
        date:
          type: string
        status:
          type: string
  securitySchemes:
    X-PM-Access-Key:
      type: apiKey
      in: header
      name: X-PM-Access-Key
      description: Your API key ID (UUID). Generate it at polymarket.us/developer.
    X-PM-Timestamp:
      type: apiKey
      in: header
      name: X-PM-Timestamp
      description: >-
        Unix timestamp in milliseconds. Must be within 30 seconds of server
        time.
    X-PM-Signature:
      type: apiKey
      in: header
      name: X-PM-Signature
      description: Base64-encoded Ed25519 signature of timestamp + method + path.

````

This documentation is built and hosted on [Mintlify](https://mintlify.com), a developer documentation platform.