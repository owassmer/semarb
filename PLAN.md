# SemArb — Canonical Operating Architecture

## I. Mandate and economic objective

SemArb compounds **one reconciled bankroll repeatedly by at least 100× as an operational floor inside an unbounded, multiscale trajectory**. The desk observes the unrestricted global information universe to value and trade every legally executable contract across every venue, asset class, clearing regime and authoritative source, including those that appear tomorrow. An observation can inform an action anywhere, even where the desk cannot trade at the observation's origin.

Owen's standing mandate commits the full venue-reported balances of every connected account to this optimization. Holding cash competes for the same capital. Apply each actual entitlement, segregated pool, mandate, loss bound and encumbrance. Execute qualifying actions through ordinary custody without repeated confirmation. Carry cumulative losses, positions, reserves and outstanding exposure across sessions, deployments and restarts until discharged. Owen alone changes the mandate.

**The product is a continuously executable, jointly funded policy over the evolving world.** Every change that alters the best use of capital can alter this policy immediately. The desk simultaneously discovers new opportunities, reprices existing opportunities, manages live commitments, learns and acts.

This document specifies the operating mechanism. [ACCEPTANCE.md](docs/ACCEPTANCE.md) binds the full outcome, [the ontology](docs/ONTOLOGY_SPEC.md) defines domain meaning, [the mathematical contracts](docs/mathematics.md) supply the hypotheses of each reduction, and [System One](docs/SYSTEM_ONE.md) defines governing interpretation. A named venue, action, source, capital scale or representation is an instance of the general mechanism. All acceptance floors apply together.

### The decision rule

At information state \(s\), let \(\Pi_{\mathrm{funded}}(s)\) contain all nonanticipating policies satisfying the pathwise constraints in section VI. A policy can condition its next act only on information available by that act. Let \(\Gamma_s\) contain every admissible world and execution trajectory consistent with constitutive evidence. Let \(K_s\) contain the calibrated joint laws over those possibilities, including responses to the desk's interventions. Every law leaves the hard solvency domain \(\Gamma_s\) intact.

Optimize worst-case expected compound log growth per unit of elapsed time. For a policy \(\pi\), joint law \(P\), and wall-clock horizon \(T\), let \(G_T^\pi\) be cumulative net log wealth change in the common executable numeraire, adjusted for external capital flows. The continuing objective is

\[
  \sup_{\pi\in\Pi_{\mathrm{funded}}(s)}
  \inf_{P\in K_s}\liminf_{T\to\infty}
  \frac{\mathbb E_P[G_T^\pi\mid s]}{T}.
\]

An asymptotic rate can erase a one-time gain, a loss or the cost of waiting. Resolve the current decision by funded continuation advantage. For a common future wall time \(u>t\), compare policies \(\pi\) and \(b\) from the same state under each admissible causal law \(P\). Let \(V_P(s_u)\) be remaining log-growth value from that state under the common continuation rule, relative to the same reference wealth and time convention. Use

\[
 D_P(\pi,b)=\mathbb E_P\!\left[
    G_{t:u}^{\pi}-G_{t:u}^{b}
   +V_P(s_u^{\pi})-V_P(s_u^{b})\mid s_t
 \right].
\]

Include all reinvestment through \(u\) in the interval gain and all later consequences in the continuation. A common law maps each intervention to its own conditional outcomes. The lower bound on \(\inf_{P\in K_s}D_P(\pi,b)\) establishes robust paired improvement when positive. Maximize continuation among rate-optimal policies. During search, preserve certified improvements over the incumbent and compare against hold. Never discard a finite opportunity solely because it disappears in the long-run average.

Carry the full successor state, outstanding claims, remaining capital schedule and continuation value through every finite decision boundary. Under the semi-Markov hypotheses, price a transition at candidate growth rate \(\rho\) by its joint expected
\(\Delta\log W+h(s')-h(s)-\rho\Delta t\), where \(h\) is continuation value. Under renewal hypotheses solve the corresponding gain-to-time ratio. Preserve one coupled law through the whole comparison, including future actions and the hold alternative. Independent worst cases for different legs, actions or dates can describe an impossible world. Use a stagewise adversary only where the law family permits that decomposition.

Compare action and hold at the same evidence, resources, outstanding commitments and clock. Hold includes carry, maintenance, expiry and all obligations already incurred. Certify incremental advantages under common admissible laws. Keep the robust objective, a bound on paired improvement and the global optimality gap distinct. Simultaneously price opportunity cost, impact, partial fills, residual inventory, recovery and redeployment. Count overlapping elapsed time once. Capital becomes available at each actual release, including releases before settlement.

**Realized growth** comes from reconciled cash after fees, rebates, financing, impact and incomplete-trade losses. Record external flows separately. Trace committed principal by pool and lot through its actual release times \(\tau\), including open balances still unavailable. Report realized net cash, net cash per elapsed hour and compound growth alongside the capital recovery schedule. Count each cost once. Keep model values, shadow outcomes, wire emissions, acknowledgments, fills and reconciled results distinct.

## II. One world, independent progress

The canonical realization is \(Z^*=\mathcal W/{\sim_{\mathcal Q,\mathcal T}}\). Two histories are equivalent exactly when every admissible query gives the same answer after every admissible continuation. Preserve distinctions that a future update could reveal even when today's prices coincide. Remove gauge distinctions such as aliases, wire spelling and presentation order from economic logic. Preserve their original evidence for attribution.

For encoding \(z\), transition \(T\) and query \(q\),

\[
 z(T(w,u))=T_Z(z(w),u),\qquad
 q_Z(z(w))=q(w).
\]

Every canonical transition has one authoritative writer per key and ownership epoch. Parallel shards implement disjoint transitions. Cross-shard effects publish atomically wherever their consequences must be observed together. Materialized reads are projections of the same state. Readers attach directly to published state and subsequent changes.

| Object | Sole transition authority | Published product consumed downstream |
|---|---|---|
| \(\mathcal E,\mathcal U\) | Source acquisition and identity | Immutable observations, declarations, complete source membership, references, amendments, availability and continuity |
| \(\mathcal M\) | Ordered feed handlers | Current books, prices, release values, flow, lifecycle, source progress and path-dependent sufficient state |
| \(\mathcal S\) | Governing compiler | Versioned terms, meanings, settlement programs, structural factors, competing readings and their evidence |
| \(\mathcal B\) | Custody | Exact balances, commitments, exposures, reusable resources, execution identities and reconciliation |
| \(Z^*,K\) | Shared world representation and learning | Causal state, joint predictive laws, uncertainty, calibration and model revisions |
| \(\Gamma,\mathcal F\) | Exact kernel applied to authoritative inputs | Admissible consequences, feasible transitions, bounds, witnesses and counterexamples |
| \(\mathcal A,\Pi\) | Joint optimizer and policy compiler | Complete opportunity space, funded incumbents, continuation values and executable policy generations |
| \(\mathcal D\) | Each producer for its outputs, using one dependency protocol | Forward support, reverse incidence, membership predicates, time boundaries and invalidations |
| \(\mathcal H\) | Permanent recorder | Ordered immutable evidence, causal reads, authority transitions, actions and outcomes |

The tape is the primary historical record. Its order resolves recorded causality and makes replay deterministic. **Neither the tape head nor the progress of a universal fold is a permission to value, publish, trade or cancel.** A slow consumer delays only results for which it possesses indispensable, unavailable evidence. Market handlers, custody, interpretation, prediction, optimization, execution and recording advance independently.

## III. Publication, causality and invalidation

### Identity and reads

Use the following logical records across all domains. Their fixed-width references resolve to immutable, versioned data.

~~~text
SourceVersion = (source, stream, epoch, native_position, revision)
Observation   = (source_version, content_digest, source_time, receipt_mono,
                 receipt_wall, available_at, clock_uncertainty, valid_interval)
Publication   = (owner, epoch, revision, parent, changed_keys, withdrawals,
                 causal_parents, coverage, valid_interval, content_root)
ReadSet       = (positive_reads, absence_and_membership_reads, path_state,
                 source_frontiers, clock_bounds, next_boundary, authority)
PolicyId      = (owner_epoch, generation, scope, policy_digest)
ExerciseId    = (policy_id, branch, slot, occurrence)
~~~

Source position follows the source's own ordering and correction semantics. Preserve source time, both receipt clocks and first usable time separately. Use monotonic deadlines and synchronized wall time with explicit uncertainty. Respect both validity in the world and knowledge at decision time. Later corrections change future state while preserving earlier knowledge.

A reader takes an immutable root and its causal parents. A coherent read includes the causes of each included effect, one consistent revision of shared facts, and complete required stream prefixes. Bind related writes to one commit identity. Publish a snapshot and its successor cursor together. A subscriber applies changes from that cursor, detects missing parents and repairs only the affected projection from a coherent replacement. A slow reader cannot hold a writer or force another reader back to genesis.

A source frontier states exactly what has been covered, where gaps exist and which keys can be affected by an outstanding change. A recent heartbeat proves only what that protocol guarantees. A declaration, reference, amendment or uncertain gap immediately fences the smallest scope that can soundly contain its effects, before slow interpretation starts. If its reach is still unknown, include every possible dependent until narrowed. An independent source continues. Neither age alone nor a small difference in receipt numbers establishes completeness.

### Propagation rule

1. Apply each ordered change once at its owner. Preserve every intermediate event needed by any query or continuation, including transient crossings, prints, path fixings, queue state, corrections and private fills. Coalesce downstream replacements only for projections whose answers and future transitions are invariant to the omitted intermediate states.
2. Publish invalidation with the triggering change. Index positive reads, absence claims, ranges, candidate populations, shared resources and open discovery queries. A new member must reach computations that have never seen its key. Include deleted edges through the old graph and newly exposed edges through the new graph.
3. Propagate to the least affected closure. Maintain both directions of every relation. Resolve cyclic dependencies as coupled components. Reuse a derived result only where its full support and validity predicates still hold. A repeated declaration may change provenance, authority, freshness, precedence or applicability while preserving its compiled payoff.
4. Install replacement values and dependency edges in one publication. A reader sees a coherent prior state still valid for its use, a coherent successor, or an explicit local block. A delayed completion cannot resurrect a withdrawn revision.
5. Schedule the earliest time an answer can change, including clock uncertainty, source releases, contractual samples, eligibility, fee tiers, financing, expiry, risk boundaries and capital release. Time alone advances the policy. Compile continuous dependence into functions and crossing predicates between discrete boundaries.

The work for an update follows changed inputs, affected relations and necessary coupled computation. Preserve dense global effects when real. Repeated full scans to discover what changed are forbidden. World states carry economic meaning. Missing processing triggers immediate acquisition or repair and local exclusion of unsupported claims. It never becomes an economic default, a zero price, a permanent unread state or a silent omission.

## IV. Physical operating architecture

~~~mermaid
flowchart TB
    E[Global evidence and private events] --> M[Independent feed handlers]
    E --> S[Authoritative meaning and discovery]
    E --> B[Exact custody]
    E --> H[Permanent evidence]
    M --> Z[Shared predictive state]
    S --> Z
    H --> L[Continuous learning]
    L --> Z
    M --> P[Maintained joint portfolio]
    S --> P
    Z --> P
    B --> P
    P --> A[Certified policy publication]
    A --> R[Compiled reaction]
    M --> R
    S --> R
    B --> R
    R --> X[Exact admission and wire]
    X --> B
    X --> H
    X --> Z
    B --> H
    P --> H
~~~

### Market and primary evidence

Acquire the entire reachable universe of active, scheduled, closed and settled instruments, observable non-executable markets, primary authorities, clearing and capital rails. Discover the full population through complete pagination, reference closure, subscriptions and amendment tracking. Domain behavior enters as open declarative data. New languages, media, protocols, payoff forms, sources and clearing regimes require zero venue, ticker, phrase, team or product branches in core logic.

Shard ordered handlers by actual stream dependencies. Intern identities at declaration into dense, generation-protected slots. Decode exact wire units directly into fixed-point ticks and lots with declared scales and lossless wider representations where required. Publish coherent books through versioned shared memory, using a single writer per slot and immutable snapshots or sequence-checked buffers. Maintain a separate ordered change stream for consumers that require paths. A direct cell read supplies current state without an archive traversal.

Keep full depth distinct from top-of-book, origin liquidity distinct from mirrors, and first releases distinct from revisions and lifecycle determinations. A calm book retains its raw identity and uses only contiguous evidence from its own live stream epoch for freshness. A gap, retirement, halt or disconnect invalidates affected state immediately. Resumption requires a coherent replacement with fresh authority. Preserve path gaps for consumers that need the missing transitions.

### Governing meaning and discovery

Follow every reference in both directions to closure. Bind mutable sources by timestamped immutable content, exact spans, issuer, effective interval and ordered amendments. Index the full corpus hierarchically. Compile each changed clause in a deterministic, bounded, zero-decode forward pass. Preserve quantifiers, units, arbitrary arity, timing, inheritance, fallback, exercise, review, discretion, undefined, void and graded cash consequences. Resolve order by governing precedence and issuer lineage. Equivalent corpora produce identical meaning independent of arrival order.

Maintain one provenance-stratified credal hypergraph. Information flows upward from facts through declarations, definitional equality, normative consequence and query hypotheses. Constitutive acts and reports have distinct force. A query assumption stays inside its query. Preserve exact disjoint exhaustive partitions, calibrated abstention, competing interpretations and cross-claim joint support. Only established constitutive restrictions exclude worlds from \(\Gamma\). Price reading failure as a possible loss in \(K\). Clearing rules can establish an independent constraint while an unrelated text question remains open.

System One publishes the complete compiled relation and subsequent scoped removals and replacements with their versions. Use `Factors` for snapshot attachment and `FactorsSince` for incremental delivery, with gap repair and immediate invalidation. Bind consumers to published factors, authority, effective periods and withdrawal sets. Remove the semantic replica and independent corpus interpretation from `decide`. Perform catalog lookup, source acquisition and term binding before policy admission. A relevant revision fences its consumers even while the new factor is being computed.

### Predictive intelligence

One owned, continuously trained representation serves reading, prediction, discovery and strategy. Filter ordered streams recurrently, treat unordered sets permutation-invariantly and preserve equivariance under updates. A forked read leaves state unchanged and agrees with the same query in isolation. Missing data and missing time are distinct from zero. Preserve exact structural distinctions alongside learned geometry. Novel regimes widen \(K\).

Price every new claim from its meaning and relationships before its first trade. Discover economically material associations in both directions across arbitrary arity, domains and horizons. Retain joint distributions across settlement, source revisions, future flow, depth replenishment, queue priority, latency, hidden liquidity, impact, counterparty selection, fill and payout covariance, future opportunities and capital recovery. Condition dynamics on observable desk interventions. Keep private balances, authorization caps and noncausal accounting inputs out of predictive heads.

Train the encoder and all heads together from the first observable trajectory, governing determination and exact counterexample. Issue forecasts durably with `training_cut ≤ issued_cut < first_usable_determination` and before close and settlement. Score before updating on the outcome. Apply proper scores and exact anytime-valid calibration bounds. Incorporate settlement, fills, slippage, incomplete execution and counterexamples into the next eligible state. Start with explicit conservative execution assumptions where contact evidence is absent. Preserve uncertainty through the joint comparison. Publish laws, sufficient statistics, coverage and withdrawals independently of training and archive traversal.

## V. Joint portfolio and continuation

Maintain one persistent opportunity graph and one coupled optimization problem. Every action is a state transition with a trigger, authority, executable quantity, dated resource effects, outcome law, obligations, next actions and recovery schedule. Generate actions from declared rights, obligations, routes and observable opportunities. Hold, take, quote both sides, amend, cancel, hedge, unwind, slice, probe, replicate, exercise, convert, negotiate, respond to auctions and RFQs, transfer, finance, earn carry, acquire information and improve computation all compete in this space. A newly declared act enters through the same transition algebra.

### Persistent mathematical state

- Maintain the executable menu by stable identities for claims, native batches, price levels, routes, lots and capacity. Insert, amend and withdraw the exact changed quantities and terms. Maintain positions, working orders, standing quotes, contingent branches and unexposed books through the same incremental path.
- Index exact structural components, joint payoff programs and all statistical couplings separately. Preserve common shocks and latent dependencies when decomposing algebraically independent components. A component split, merge or new source changes its incidence and every affected bound.
- Maintain sparse primal and dual rows, basis or factorization, incumbents, active constraints, separation witnesses, exact brackets \([L,U]\), policy regions and continuation values. Rebind a change by identity, preserving unaffected rows, native orders and debit expressions across reordering. Apply and reverse residual bound edits without copying the universe.
- Use incremental sparse numerical search for proposals and exact rational certification for every decision-bearing result. Price omitted columns and separate violating worlds, paths, knots and tail rays until the relevant bounds close. A pruning certificate states the region in which it dominates and the changes that reopen it. No arbitrary top-K, fixed leg count, horizon, world sample or component-size limit determines coverage.
- Couple components through all shared resources and laws. Derive endogenous scarcity prices \(\lambda_v\) per pool and date. Compare early release against hold using the value of actual redeployment. Price a transfer through both its debit and destination availability, including transit risk, fees, carry and the successor portfolio. Value a further observation or computation by its funded continuation improvement net of time, decay and inquiry cost. Respect \(0\leq\mathrm{VoI}\leq\max(0,U)-\max(0,L)\) under the corresponding bracket.

### Joint policy selection

Solve active and future conditional uses of capital together. Represent shared history by common decisions until observations distinguish the branches. After divergence, optimize recourse on what the desk then knows. Include every feasible ordering of crossings, including reversals, repeated triggers and partial fills. Share resources across branches only when exact reachability and enforced exclusion make their simultaneous use impossible. Reprice alternatives against the same resources. Arrival order of solver results confers no funding priority.

Publish a certified, economically preferred funded incumbent as soon as it qualifies. Continue improving it under the remaining bounds. An interrupted search preserves its incumbent, frontier, evidence and remaining gap. A timeout with no new qualified action carries zero authority to declare hold or revoke a valid generation. A completed hold supersedes the relevant policy and initiates any required cancellations. Existing orders retain their obligations until custody establishes release.

## VI. Exact authority and one conserved bankroll

The pure, zero-dependency `#![no_std]` exact kernel owns canonical state transitions and every capital-, payoff-, fee-, margin-, solvency-, financing- and conservation-bearing rule. `view` decodes, indexes, folds wire evidence through the canonical transitions and exposes exact projections. Adapters preserve precision and decision-bearing fields. The extracted kernel and canonical ontology carry Lean 4 refinement through the formal seam. Use one verifier with exhaustive `Established`, `Refuted(kind, witness, violation)` and `Rejected(reason)` outcomes. Route counterexamples into separation, interpretation and learning.

A Tier-1 surplus holds under all applicable constitutive worlds and execution paths after costs. A Tier-2 edge additionally depends on calibrated coupled laws and consumes authorized risk. Both require pathwise solvency over all of \(\Gamma\). Neither tier waits for the other's opportunity set to become profitable.

### Custody state and admission

At trading inception record each keeper's attested opening balances, positions and outstanding orders at every stated scope. For each account, asset and instrument maintain

\[
  B(t)=B(t_0)+\sum_{t_0<u\leq t}\operatorname{posting}(u).
\]

Reproduce every posting exactly once at native precision from its causal occurrence and applicable declared term. Keep corrections, busts, commissions, financing, rebates, rewards, asset conversions, transfers and settlement explicit. Preserve the keeper's statement separately from the derived amount. An unexplained residual blocks further risk increase on that account immediately. Continue independent deployments of capital and admissible risk reduction.

For every admissible world, reachable execution history and intermediate prefix, apply both the keeper's admission and maintenance rules. Account for outstanding grants, orders, wire uncertainty, arbitrary partial fills, prices, haircuts, currency changes, borrow, margin calls, variation, liquidation, financing, delivery and cumulative realized losses. Represent shared liability with exact support functions, factorized constraints or certified sound envelopes under their hypotheses. Avoid exponential enumeration of fill subsets and fixed basket limits. A maturity surplus cannot finance an earlier shortfall.

- Each physical quantity of executable depth has one capacity identity across mirrors, synthetic routes, branches and self orders. Exclude self-trades. Each owned lot and unencumbered unit of collateral has one spend authority.
- Joint reservations include every simultaneously or sequentially reachable exercise. Consume by durable identity. A successor inherits all outstanding exposure of its predecessors. Release resources only on authoritative evidence of the corresponding release. Unexecuted proceeds, unconfirmed transfers and pending cancels confer zero new buying power.
- Use native atomicity only when the keeper enforces it. Apply portfolio margin and originating-event credits only where established. For coupled cancel relief enforce \(\max(\mathrm{existing},\mathrm{postCancelFloor})+\mathrm{added}\leq\mathrm{cash}\) on the applicable pool. Permit risk-reducing cancels at zero free headroom. Gate each dependent second phase on confirmed first-phase release.
- Bind exact post-grid quantities, tick sizes, nonlinear ticket costs, dynamic tiers and role-specific terms to the actual outgoing payload. Custody derives cumulative admission from those bytes and current resources using the same kernel. A duplicate, reordered status or restart cannot release or spend authority twice.

## VII. Policy publication and physical execution

### Independent generations

Each economic event drives both immediate reaction and strategic maintenance. The market, upstream, source, law, time and custody publishers signal the affected policies and optimizer rows directly. A book-only change can initiate a new comparison, replace a quote and publish a new grant with identical custody and catalog revisions. Multiple generations may cite the same evidence prefix. A change to one scope preserves every unrelated generation.

Maintain the following separate identities.

| Identity | Function |
|---|---|
| Evidence read set | Which facts, completeness assertions, uncertainties and clocks justify the decision |
| Policy generation | Which version controls a scope and which predecessor it replaces |
| Custody reservation | Which jointly certified resource rights remain available or encumbered |
| Exercise identity | Which branch occurrence can consume which authorized slot exactly once |
| Tape position | Where evidence and transitions are recorded for reconstruction |

A policy embeds its read set, calibrated law version, validity region, temporal boundaries, exact price and size functions, inventory skew, activation and invalidation predicates, contingent sequence, adverse paths, joint capacity certificate, residual transitions and cancellation authority. Certify the entire guard region through expiry, including companion inputs, within-region extrema and time dependence. Split at changes in validity or action. Cover future price, depth, flow, source, lifecycle and resource transitions through one general compiler.

1. **Prepare.** Resolve authoritative terms, bind dependencies and wire templates, reserve joint capacity, compile exact checks and establish authenticated transport. Custody returns the admissible complete alternatives with their resource versions and slot identities. An incomplete bundle cannot arm.
2. **Publish.** Install the new immutable policy and resource ownership atomically for the coupled scope. Recheck versions at commit. Fence the old generation against fresh exercise. Retain spent slots, pending writes, uncertain orders and all predecessor liabilities. A failed preparation leaves still-valid independent authority intact.
3. **React.** A changed input indexes dependent predicates directly. Evaluate the compiled policy against coherent current reads. Select the certified transition, including quantity, execution priority, hedge and cancel obligations. An uncovered new state immediately enters strategic pricing. Independent armed regions continue.
4. **Admit and emit.** Serialize only competing resource transitions. Check authority, exact wire terms, current reservations, bounds and causal predicates. Commit the unique pre-send intent and its evidence dependencies durably through the dedicated custody log. Immediately before transmission enforce the monotonic deadline and all live fences. Emit through the prepared transport. A pre-write refusal is distinct from any possibly transmitted order.
5. **Advance.** Apply every partial write, acknowledgment, reject, fill, cancel, timeout, correction and settlement to the outstanding state. Retain exact byte offsets. After ambiguous transmission reconcile by durable identity before any retry capable of duplicating exposure. Recompute residual authority and activate dependent hedges or cancellations immediately.

### Isolation and budgets

Use independent execution cores, preallocated bounded channels, dense slot indexes, stable shared-memory publications, prebound payloads and warm transport. Move allocations, destruction, connection establishment, catalog lookups, corpus work, model training, historical replay, global search, general serialization, archive flushes and compaction outside the reaction lane. The custody write-ahead log has independent durability and scheduling. Never drain the public archive to send an order. A slow socket yields to siblings. Reserve cancellation capacity independently of entry traffic.

One host-wide governor accounts for every published and live-reported quota, burst window, endpoint cost and throttle across accounts and routes. Allocate scarce capacity by marginal funded growth or information value per unit. Urgent cancels, hedges and expiring opportunities preempt background requests. Maintain persistent direct transports and eliminate avoidable polling, handshakes, copies and routing delays.

| Boundary | Required operating budget |
|---|---|
| Decode, book transition, fast risk check, cancellation trigger | Nanoseconds to single-digit microseconds p99.9 under peak bursts |
| Compiled reaction from incoming wire through view transition, decision, exact certification, durable custody and actual outgoing wire emission | **Below 50 µs p99.9** under peak recorded load, with zero slow-path head-of-line blocking |
| Menu, credal and portfolio maintenance across the complete universe | Sub-second end to end, down to sub-millisecond incremental updates, including assembly and publication |
| Indexed semantic routing and standing numeric updates | Microsecond-scale traversal and nanoseconds to single-digit microseconds for compiled numeric updates |
| Incremental clause compilation and repricing | Microseconds to sub-millisecond per clause, low single-digit milliseconds p99.9 for a complete novel multi-clause contract |

The strategic budget includes all work before the policy becomes actionable. A search deadline includes assembly and honors interruption throughout. Maintain certified responses while harder global improvements proceed. Record actual ingress, availability, admission, wire emission, rest, acknowledgment, cancel and recovery instants with clock bounds. Local IPC completion is an intermediate event. Latency and race outcomes enter the execution law.

## VIII. Durable continuity, recovery and replay

Each owner continuously publishes a recoverable immutable state root, schema and code identity, causal parents, high-water marks and a successor stream. Include all sufficient state that future updates can distinguish, including in-flight source assembly, unresolved trials, model state, effective factors, optimizer bounds, outstanding exercises, exposure, reserved capacity and idempotency records. Persist ownership epochs and exact resource transitions. Compact obsolete working state only after its remaining consequences have a sufficient representation and the original evidence is retained.

A replacement attaches to a coherent set of roots, subscribes without a gap, applies only missing changes and acquires authority by a fenced handover. The incumbent serves until transfer. A standby resumes outstanding obligations before acquiring new spend authority. A failed owner is fenced before failover. A disconnected stream invalidates only its dependent authority until coherent resynchronization. Predecessor commitments remain conserved through all failures.

Strategic startup consumes current publications immediately. Keep a ready replacement or restore directly from maintained state. Repair missing projections independently. Prohibit genesis replay, a global frontier wait, accumulation of decoded history for later processing and any current-state rebuild proportional to tape age on the path to participation. A schema change builds its replacement alongside the serving system. A new release preserves the trading era, open trials, pending orders, calibrations and live protections.

The recorder preserves raw external evidence, source epochs, timing, cited read digests, issuance and model versions, exact certificates, policy generations, intent bytes, transport receipts, economic attribution, and keeper outcomes. Preserve lossless burst capture and crash-safe sealed segments. Recover torn tails without sequence reuse. Canonical replay over the recorded tape reproduces identical views, positions, obligations, and reconciled cash (0 residual), and independently re-verifies every emitted order's, policy's, and forecast's exact-kernel certificate and causal (no-hindsight) validity against its cited evidence. Pure functions remain deterministic on equal inputs, while live asynchronous scheduling, solver interruption timing, and concurrent publication races are execution gauge — never serialized, fenced, or journaled to force offline replay to re-derive live decision timings. Offline reconstruction may traverse the full historical record.

## IX. Production authority and economic closure

The following substitutions are mandatory throughout ordinary live operation, failover and replay.

| Remove from the operating path | Canonical replacement |
|---|---|
| Global progress gate, `moved` tied to follower steps, policy generation tied to `cut > previous` | Dependency events and time boundaries schedule work. Independent scoped generations authorize it. |
| Duplicate catalog and System One folds in strategy | Direct attachment to canonical semantic roots and scoped replacements |
| History-first startup and deferred event queues | Current sufficient state, lossless bounded handover and local gap repair |
| Universe scans and fresh portfolio construction on each cut | Persistent incidence, exact change propagation and reusable solutions |
| Active-first allocation followed by branch-by-branch spending | One causal optimization over all reachable uses of shared resources |
| Catalog round trips, global publication waits and archive drains at exercise | Prebound evidence, local live fences and independent durable custody |
| Whole-desk resets on upgrades, expiry or search interruption | Atomic scoped replacement with continuity of exposure and valid policy |

Each mechanism has one production authority. Delete superseded paths, adapters and duplicate soundness logic as their consumers move. Keep the full universe active through every transition.

The ordinary desk connects each economic opportunity to its causal evidence, joint comparison against hold, qualification interval, funding, executable authority, orders, fills, settlement, realized after-cost cash and actual capital release. Preserve opportunities that expired or were blocked, including the responsible dependency and time. Distinguish economic rejection, unavailable authority, execution loss and implementation delay. Feed these consequences back into the same predictive and allocation state.

Continuous operation includes full-universe shadow pricing, live execution under the standing mandate and complete replay under the locked acceptance contract. Infrastructure expansion is financed exclusively from reconciled realized after-fee growth where the incremental realized log-growth benefit exceeds cost. The same objective and mathematical guarantees apply from the first funded action through every subsequent capital scale.
