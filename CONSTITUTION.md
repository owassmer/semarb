# SemArb Constitution

**Approved by Owen on 2026-12-16 at 00:05:59 UTC.** [PLAN.md](PLAN.md) governs the operating architecture. This constitution binds the mathematical realization, interfaces and jurisdictions. The team owns [agreed amendments](AGENTS.md#changing-the-constitution). Approval and permission to implement remain separate decisions.

SemArb compounds one reconciled bankroll **at least 100× repeatedly**, as a floor within an unbounded multiscale trajectory. The desk observes the unrestricted global information universe to act on every legally executable opportunity, including those arising from instruments, media, sources and clearing regimes that have yet to appear. Deploy the full venue-reported balances subject to actual authority and solvency. Measure the result in reconciled after-cost cash, time and released principal.

**Build one standing funded decision function.** At any instant its executable part is machine code over live coordinates and residual spending rights. Its strategic part is the same policy problem with open regions, reusable proofs and a frontier of possible improvements. Its learning part estimates the joint consequences of interventions and identifies observations worth buying. The output of all three is one causal policy. Holding is an economic decision.

Sections 1–10 fix the construction and its costs. The Roman-numbered reference clauses retain definitions, proof obligations, shared products, ownership, retirement and the full PLAN and acceptance crosswalk. A type in the reference is a projection of the construction. It never implies another service, serialization, ledger or copy. Each paragraph describing an algorithm is normative. §10 identifies the limits of the guarantees.

## 1. The complete machine

### 1.1 What one event does

A source publishes a value capable of changing a contingent quote. The socket owner decodes it once, marks affected guards dirty, updates the source cell and commits the ordered crossing. The custody core holding the affected rights receives a slot and event sequence. It evaluates the already compiled policy using that event and the current companion cells. It can cancel, hedge or exercise before any strategic task runs. The same event alters specified sufficient statistics, coefficients and policy regions in the background. If the event escapes the certified region, the dependent grant closes before a new solve starts. Unrelated rights remain exercisable. A new generation can be prepared on the market event alone. The archival recorder, corpus reader and the latest custody event need make no progress to cause this comparison.

A private fill enters the custody core directly. It consumes the reservation, updates the actual ledger, advances residual authority and wakes every use of freed resources. The venue's statement and the term-derived posting remain independently observable. The public intervention projection, realized timing and outcome update the predictor. The next decision therefore reads a changed budget, evidence and continuation. No stage consumes a replica of all preceding stages.

~~~text
public sockets -> FEED -- cell address + crossing --> EXEC -> custody WAL -> venue
                    |                                    ^                  |
                    | changed slot                       | private reply <--+
                    v                                    |
                 VALUE -- checked executable image ------+
                    ^                         EXEC -- resource edits --> VALUE
                    |
document bytes -> MEANING -- factor handles and withdrawals
                    ^               |
                    +---- shared model version ---- VALUE
                                  ^
                             LEARN (offline device path)

owner journals -> RECORD -> sealed history -> cold reconstruction / LEARN
~~~

VALUE contains the public predictor and a privately bound optimizer. Their sole junction is an immutable public law query followed by a private exact valuation. The public input pages physically exclude private accounting fields. Model code receives no private pointer.

### 1.2 Placement and ownership

Use one Linux shared-memory execution site per physical proximity domain. A site hosts the following processes. A thread partition is the unit of parallelism inside each. A process split earns its boundary by fault isolation, authority or resource ownership.

| Process | Mutable pages and threads | Direct readers and reason for communication |
|---|---|---|
| FEED | One pinned receive loop per assigned group of ordered public channels. It owns decoder state, native ordering, the membership directory and canonical public cells. A separate acquisition thread handles enumeration and bulk retrieval. | EXEC reads cells and fences. VALUE reads the same pages for features and prices. MEANING gets new document references. The acquisition thread cannot queue ahead of a market packet. |
| EXEC | One pinned reactor per disjoint admission domain. It owns the private socket state, guard dispatch, local exact ledger transitions, quota credits, grant pointer, write buffers and session. A dedicated completion lane serves custody persistence. | No IPC between trigger, admission and transport. VALUE reads immutable resource projections. Only a reconciled public intervention leaves for learning. EXEC survives loss of every strategic process. |
| MEANING | Document DAG, typed term arena, coordinate classes, issuer and trial indexes, single-pass reader kernels and lowerings. | VALUE maps these pages for new columns and law incidence. EXEC receives a prepared binding and checks its revocation word. No catalog query at exercise. |
| VALUE | Subject filters, predictive circuit, maintained opportunity graph, master basis, search nodes and policy compiler. One mutation owner per factor component, one master owner for coupled rows, disjoint scratch for oracle workers. | EXEC receives an immutable image and installation request. VALUE has no venue credentials. No semantic fold here. |
| RECORD | Per-origin durable extent directories, sealers, replication, page retention, compression and audit readers. | Reads independently filled capture and owner logs. No actor waits for an archival cursor. |
| LEARN | Training tensors, Adam moments, immutable example references and candidate model images on the training host. | Transfers only versioned model artifacts, calibrated summaries and evaluation evidence. Service inference is local. |
| SUPERVISE | Version placement, fencing authority, process handles, clock calibration and availability measurements. | Can transfer exclusive ownership through §9. Cannot issue an economic instruction. |

Assign whole physical cores by socket locality and topology, never count SMT siblings twice. Reserve EXEC first, its independent durability path second, ordered FEED lanes third. Place the busiest causally linked public inputs and EXEC on the same NUMA node with separate cores and local memory. Isolate NIC receive and transmit queues, interrupt affinity, mlocked prefaulted hot slabs, journal device queues and page reclaim. Dedicate independent transport capacity to revocation and risk reduction. No background thread on a reserved sibling. Partition remaining CPU and memory between inference, search, recording and system service. Keep training off the live host. Model service uses local resident weights and a dedicated inference queue, with clause and strategic work outside the reaction cores.

For the historical 12-physical-core profile the placement template in locality order is EXEC 0–1, custody I/O 2, FEED 3–5, MEANING 6, VALUE 7–9, RECORD 10, host and SUPERVISE 11. The second EXEC core owns an independent rights partition or serves pre-funded protective traffic under the same owner. CPU numbers are physical ranks after topology discovery. Assign indivisible channels by decreasing worst burst work to the least loaded compatible FEED core, ties by key. Admit the layout only under the service tests in §10. A processor count alone proves no budget. Scale by splitting independent stream and rights partitions. A shared irreversible spend remains at one home. Remote sites receive only selected input projections and durably carved disjoint capacity. A prediction of remote liquidity never creates authority. Require an irrevocable interval or a fresh remote validation for any remote revocable premise. Include that communication in the measured route.

### 1.3 The only local communication primitives

Use file-backed shared arenas with 64-bit offsets, generation-protected slots and read-only consumer mappings. Writers use one 64-byte aligned control line per independently modified cursor. Allocate slabs from per-writer free lists off the hot path. Immutable objects reference other slabs by typed offset and generation. Use one single-producer/single-consumer ring per actual ordered writer–reader edge. The ring carries a 32-byte descriptor of four little-endian u64 words, `(lane_sequence, slot_generation_handle, event_offset, clock_index)`. The handle packs a local slot and incarnation in 32 bits each, with the arena identified by the lane. Rotate the arena before wrap. Extend with another arena, never truncate. Release-store the tail after writing the descriptor. Acquire-load before reading. Advance the consumer head after ownership of the referenced bytes is secured. No broadcast of general records.

For guard paths and path-sensitive statistics deliver every relevant intermediate transition. For latest-value computations use a hierarchical dirty bitmap per writer–reader pair. Writer publishes the cell, sets the leaf and then ancestor bits with release RMW. Reader exchanges dirty words to zero with acquire-release **before** visiting their children. A concurrent set either enters the visit or leaves another wake. Drain with a finite captured tail and revisit changed lanes fairly. Poll hot rings directly. Sleep cold readers via eventfd only on an armed empty-to-nonempty edge with recheck. Never run a consumer's recomputation on a feed core.

The execution ring's event offset identifies a stable old/new transition, including before/after value, version, origin time and occurrence. Read the latest slot as well. A transient breach can require cancellation even after reversal. A stale favorable crossing cannot submit against a newer unfavorable state. When a reader overruns, the writer advances its coverage fence before overwriting. Exact path readers repair from a pinned sufficient root and missing events. A hot overrun is a failed operating budget even after repair. A cold observer cannot backpressure a hot writer.

Use a single-writer seqlock over atomic words for small state and a release-swapped pointer to immutable pages for large state. Writers publish odd before mutation with a full ordering barrier then even with release. Readers acquire the initial even stamp, load atomic data, apply a read barrier and verify the same even stamp. No racing ordinary Rust loads of mutable fields. On contention skip that dependent operation, retain its event and service the next ready one. Guard reads collect the complete vector twice in the same order including generation words. Equal monotone stamps prove a common interval between collections. Validate semantic coherence and validity over that interval. A newer dependent fence defeats the read. A multi-key edit under one writer uses a shared group stamp. Independent edits commute. No global epoch scan, nested RPC or universal transaction service is permitted.

## 2. State that survives a change

### 2.1 Source, market and time

The quotient in §II requires keeping the original assertion, native order, corrected identity and path when a future question can distinguish them. Store raw bytes once per acquisition in protected ingress extents. Store one typed occurrence per established identity. A second observation of the same occurrence adds provenance. Two fills at the same time and price with different keeper identities remain two fills. Revisions name their superseded edition. Incomparable orders remain explicit alternatives when a fee or fixing could differ.

Intern names and exact dimensions on declaration. Use a segmented slot directory, 65,536 descriptors per segment. Preserve the 128-byte hot descriptor and segmented shared level arena of the book-cell design. The **new** hot layout consists of sixteen aligned atomic u64 words in order:

~~~text
seq | incarnation | stream_epoch | native_position_ref | event_ref | stamp_ref
units_ref | status_and_coverage_ref | bid_root | ask_root
best_bid_tick | best_bid_qty | best_ask_tick | best_ask_qty | path_ref | group_ref
~~~

The units word identifies signed scale, tick bands, min lots and wide escape flags. Use exact signed ticks and native lot counts in-line when representable. Otherwise reference immutable reduced numbers by offset under an explicit type tag in the units descriptor. Retain source precision, including exact binary fractions. Empty, invalid, halted, withdrawn and zero quantity have different typed meanings. Keep top-only observations in distinct slots. Map every alias to its actual origin capacity or a joint unresolved overlap constraint. Own interest subtracts its exact quantity.

Index each side by a path-compressed radix tree of order-preserving exact price keys. For native signed 64-bit ticks flip the sign bit and consume eight high-to-low octets. Use sorted compact nodes of 4, 16, 48 or 256 children with presence bitmap, cumulative lots and exact cost aggregates. Leaves hold quantity, origin, ordered queue head and slot generation. At nonuniform grid boundaries key by the monotone global tick ordinal determined from the declared bands. For a domain with no grid use an exact rational ordered B+ tree of 4 KiB pages, compare by cross-product, split on the median and merge or redistribute under half occupancy. The declared domain selects the key representation. Keep direct references to both extreme leaves.

Decode a native message, verify its predecessor, mark revocation reach, then apply all edits to private paths copied from the current root. A reduction edits quantity and queue. A deletion clears the child and repairs extrema from the nearest occupied sibling. Recompute changed ancestors once per message. Publish the new descriptor and ordered crossing records together. Retain old paths only through pinned use or a durable historical reference. Full snapshot replacement builds a fresh tree off-core, joins contiguous deltas from the snapshot base and flips the group pointer. A reconnect never bridges an unknown print, transient crossing or sample by copying the final book. This eliminates whole-ladder copying for a single price update. A native edit touches at most eight radix levels plus the queue changes, cold paging and output. Prefix depth and cost use aggregates, exact ticket and impact evaluation uses the chosen slices.

Maintain per-source live epoch, halt and completeness words shared by its slots. A heartbeat extends only its attested scope. New declarations update source membership by generation-marked enumeration with a coherent base and overlay. Maintain the old population as an indexed remainder, deleting observed keys and processing withdrawals only on a completed walk. A restatement updates provenance and validity. Compare canonical immutable terms once per changed binding. Reuse interned body, interpretation and slot on equality. Always evaluate new parent links, whole-set membership, expiry, clock crossings and reopening. No catalog scan in a book reader.

Maintain a per-owner indexed min-heap of the earliest uncertain boundary of each active primitive. A root timer is rearmed on change. Pop all due guards in causal order, publish the time event, recompute only affected crossing functions and insert their next boundary. Between boundaries evaluate exact time functions at read. A deadline on authorization, a deadline on local transmission and a deadline on origin effect are three different predicates. Local clocks cannot certify the last without a venue guarantee.

### 2.2 Dependencies without a general distribution engine

A positive watch is a direct vector of dependent IDs on the source slot. Negative and membership watches use a radix path for equality and an augmented interval tree for ranges, tagged by domain, predicate and incarnation. Keep a broad ancestor guard for each sound superset of an unresolved selector. A source insert probes these indexes even if no old match existed. An irreversible consumer checks the applicable source and region stamps directly. Querying an empty set records its coverage and predicate version.

The producer of a derived object stores its old inputs and sends a compact index edit to each watched owner on first registration or a dependency change. Insert new watches before releasing old ones. At installation compare the returned stamps to the computation's input stamps. If either side changed, re-evaluate the intersecting predicates. A concurrent event either invalidates an installed watch or changes a stamp seen on validation. The broad ancestor remains armed until registration succeeds. Only changed watch sets cross cores. Each ordinary tick reads its precomputed vector.

Use signed relational deltas (§III.4), maintaining both outgoing links and incoming reference counts. Compute the affected graph with an indexed queue over old and new edges. For deletion on a cycle remove supports internal to the affected strongly connected component, then rederive from outside seeds by semi-naive joins. For nonmonotone simultaneous conditions introduce one variable per cyclic output, conjoin defining equivalences with external premises and project all satisfying assignments by decision-diagram elimination (§4). A unique solution binds a value. Multiple admissible solutions preserve joint choice. No solution gives a checked inconsistency or a failed compiler premise. A time recurrence reads the predecessor version. It creates no combinational cycle.

## 3. Economic commitment through future decisions

### 3.1 Commit to the policy at its information set

Use the continuing rate and common-time continuation of §I. The central choice is **ex ante commitment with constrained improvement**. A new decision may improve the feasible remainder of a certified plan. It cannot reset the adversary independently on each observation. A persistent law maps every intervention to its own causal distribution. Updating beliefs changes forecasts. It cannot release a promise by deleting an inconvenient law from its original certificate.

For each committed comparison store its originating information set, reference policy, continuation convention, law program and calibration version, admissible successor model, certified lower rate and paired continuation floors, horizon or invariant proof, delivered prefix and reach factors. Call each claimed lower bound a promise. Only bounds actually established may be promised. Keep approximations with their proved directions. Retain a separate objective upper bound. A new observation picks a branch of the committed controller. Execution of that branch already has authority. It need not win a fresh local maximin test against hold.

For a finite comparison at ancestor \(a\), define under each original law \(\theta\) the promised score \(L_a\), baseline-inclusive total \(J_{a\theta}\) in the promised units, and remaining conditional value \(v_\theta(h)\) at the observed information history \(h\). Include the fixed comparator as a subtracted term in \(J\) for a paired promise. Let \(p_{a\theta}(h)\) be reach under the committed prefix, including desk randomization. Calculate the residual obligation

\[
b_{a\theta}(h)=v_\theta(h)-
  \frac{J_{a\theta}-L_a}{p_{a\theta}(h)} .
\]

When reach is positive, accept a splice \(v'_\theta(h)\) only if \(v'_\theta(h)\ge b_{a\theta}(h)\). Indeed its ancestor value is \(J_{a\theta}+p_{a\theta}(h)(v'_\theta(h)-v_\theta(h))\). Prefix terms and unmodified siblings cancel. At zero reach keep the original law's unaffected inequality and every hard funding path. For uncertain reach check the undivided inequality jointly for every admissible reach and kernel. Never divide interval endpoints independently. For continuous observations apply the identity to measurable policy regions using the unnormalized reach measure and conditional kernel. A change on a null set provides zero ex ante gain and still requires pathwise admission.

**Do not accumulate a chain of ancestor solves.** For the same conditional law, units, terminal convention and remaining score functional keep the pointwise maximum of all required floors. On reaching child \(j\), translate a parent obligation \(b\) using the old continuation values of its siblings. For parent conditional value \(v=\sum_i p_i(g_i+v_i)\) the child threshold is \(v_j-(v-b)/p_j\). Translation is monotone, so it commutes with maximum. This is an exact sufficient statistic for that class of promises. Compile the upper envelope as a shared maximum circuit with dominance proofs. Keep inequivalent laws, comparators, clocks or state-contingent residuals as separate rows. Canonicalize affine rows by positive scaling, merge exact duplicates, and remove a row only by a dual implication proof on the current successor domain. A hidden-state information set uses conditional mixtures including all compatible hidden paths.

At a simultaneous change of disjoint subtrees charge \(\sum_j p_j(v'_j-v_j)\) once to each originating row. For nested changes replace the highest changed subtree once. When branch probabilities change inside a replacement, recompute that subtree's occupancy under the intervention. Before observing the branch, commit all permitted future revisions to a joint slack allocation. For a finite partition store nonnegative credits \(c_j\) with \(\sum_j c_j\le v-b\) for each law. Enforce \(p_j(v'_j-v_j)\ge-c_j\) for every child, including those unreached on the actual run. The one-child formula above spends the full available slack on that child and fixes the other siblings. Use it only for that allocation. Optimize the credits jointly with the policy. For nonatomic observations allocate a measurable nonnegative density \(c(h)\) with integral at most the slack under the conditional reach measure and require \(v'(h)\ge v(h)-c(h)\) almost everywhere. Never use point probability zero to delete a positive-measure family of deviations. Preserve all hard obligations even on null histories. A joint recertification before divergence may reallocate the credits. After observation the chosen child inherits its assigned floor and cannot borrow from counterfactual siblings. Preserve previous fields on crash.

**Required counterexample.** At H and T with probability one half under A and B, values H=(2,0), T=(0,2) imply \(J_A=J_B=L=1\). H inherits floors (2,0). Replacing H by (0.9,0.9) gives (0.45,1.45) at the origin. Reject it. A replacement (2,0.9) preserves both floors. With a weaker original floor 0.8, H inherits (1.6,−0.4), so (1.7,0.5) is feasible under that promise. Feasibility and superiority remain separate tests.

### 3.2 Infinite continuation, revisions and stopping

On a continuing region carry one bias certificate per persistent law. A replacement using the same potential must preserve the lower inequality
\[
\mathbb E_\theta[\Delta \log W-\rho_a\Delta t+h_\theta(s')-h_\theta(s)\mid h]\ge0
\]
for the selected action distribution, across every reachable information state of the certified region. At exit include the incoming boundary value of the successor policy. Summation cancels internal potentials. Require divergent elapsed time, integrable increments, valid conversion to wall horizons and a vanishing terminal bias and overshoot per unit time. For a change of potential prove the bridge at each entry and exit or recheck the combined region with the original boundary potentials. This is a sufficient certificate. A policy failing a particular potential remains eligible for the full occupation and separation problem. Certify delayed improvement over multi-step blocks with the same boundary test. An isolated finite tail with equal limiting rate still faces the continuation promises above.

At an event, first enforce immutable contracts, hard solvency and scope fences. Then intersect the inherited feasible set with current authority and current calibrated requirements. Compare **permitted deviations** with the already committed residual under the current evidence and §I ordering. Hold competes as a feasible complete plan at inception and as a deviation subject to inherited promises thereafter. Always score unconstrained hold as diagnostic. Release promises on actual discharge, explicit expiry of the proved interval with residual transferred, or a proof of implication by successor promises. A changed model alone cannot erase a commitment. Retain old law evaluations for living promises alongside current evaluation using immutable parameter references.

A new observation anticipated by a law uses its conditional continuation. A refuted factual premise, revoked mandate, unexpected support expansion or destroyed feasibility fences the affected authority. Attempt a constrained repair preserving every surviving promise. On proved impossibility record the counterexample, affected origin, lost bound and actual economic consequence. Protect existing obligations and establish a new comparison from the actual state. Never continue reporting a broken guarantee. Timeout does not prove impossibility.

This choice uses the persistent-model sequence form in [FundedGrowth](lean/SemArb/FundedGrowth.lean) and the bias bridge in [ContinuingPolicyDual](lean/SemArb/World/ContinuingPolicyDual.lean). Rectangularity is a specific condition for recursive multiple-prior optimization. The construction retains the original feasible policy and its law-indexed obligations instead of enlarging the adversary. [Epstein and Schneider](https://www.sciencedirect.com/science/article/pii/S0022053103000978) · [Hanany, Klibanoff and Marom](https://www.sciencedirect.com/science/article/pii/S0888613X11000995)

## 4. From an assertion to a payable consequence

### 4.1 One interpreter and one checker

A quote can depend on a clause, an issuer's power, a rounding boundary and a specific observation vintage. Preserve the shortest proof of every independent support plus the support index needed to recover alternatives on deletion. Hash-cons typed expressions by constructor, physical dimensions, ordered operand handles and exact literals. Test structural equality on a hash match. Intern provenance separately so two issues of one sentence share computation and retain different legal effects.

~~~text
Value d   = Defined(d, Q) | Undefined(cause, span)
Term d    = Literal | Read(coordinate, vintage) | Bind(value,body)
          | Apply(primitive,ordered_inputs) | Case(ordered_guards,branches,otherwise)
          | Fold(ordered_domain,initial,step,termination_witness)
EffectIR  = (precondition, events, simultaneous_postings, deadlines, successor)
ProofNode = (rule, earlier_nodes, statement, cited_inputs, domain)
~~~

Primitive signatures include units and rounding direction. Lower sums, products, Euclidean division, comparisons, calendar lookup, quantization and indexed reads to a topologically ordered register file. Evaluate a case only on its applicable branch, with the rule's own semantics for partiality. Evaluate postings against the same pre-state, aggregate by account and dimension, then check the complete successor using §VI. A split effect has separate ordered transitions. A new economic operator requires a definition over this algebra or a refined extension before its use. Store an integer as sign and minimal little-endian base \(2^{64}\) limbs with one zero. Reduce a rational by gcd to positive denominator, cross-cancel before multiplication and compare by signed cross-products. Inline small limbs. A proved range permits fixed-width lowering. Check overflow before publication and route a range escape to the full representation. Calling an approximate method never establishes a sign.

The only constructors of checked values are eliminators of the pure exact kernel. Replay a proof in dependency order against actual typed inputs. Verify substitution, authority, support, reachable state, equality or inequality and conclusion at each step. A proof for an interval carries endpoints, inclusion bits and monotonicity or a covering subdivision. For log of positive rational \(x\), extract powers of two so \(y\in[1,2)\), sum \(2\sum_{i<n}z^{2i+1}/(2i+1)\) for \(z=(y-1)/(y+1)\), bound the tail by \(2z^{2n+1}/((2n+1)(1-z^2))\), and enclose log two by the same series. Preserve the signed exponent. Refine overlapping signs, exploit exact product identities first. Solver, GPU, wire adapter and compiler supply witnesses. The checker alone establishes their authority. Refine the executed kernel through extraction to Lean with the same dimensions, range and failure cases.

### 4.2 One reading and factor graph

Store immutable document chunks by content. A span is (edition, modality, address interval, digest). Resolve imports by indexed worklist until every edge has an evidenced target or explicit source uncertainty. Tokenize bytes reversibly with offsets. Project image patches, audio frames and structured fields to the same span coordinates with their native evidence. Use one multilingual disentangled relative-attention encoder, 12 layers, width 768, 12 heads, feed-forward width 3072, with foundation weights and zero-initialized residual output adapters. These are the initial model dimensions. Weights, tokenizer, tensor shapes and rounding belong to the model identity. Tile attention in 4096-token blocks, combining block maxima, exponent sums and weighted values across the entire connected input. Tile size never limits reach.

For token matrix \(H\), score starts and ends with two linear maps. Score span \(i:j\) by their sum plus a biaffine endpoint score per type. Concatenate the endpoints, learned softmax pool over the span and its structural coordinates, then linearly project. For each typed argument edge score the projected pair by a type-specific bilinear form plus role and lineage features. Score higher arity by applying a shared role map, summing by role and applying a two-layer GELU head to the concatenation of role sums and predicate. Maintain exact candidates separately from scores. A block of candidates can share a packed chart node only with the same outgoing interpretation. For each admissible partition cell use the same head on its features, the question and the sum of transformed cell features. Include an explicit learned residual completion. Normalize over the compatible joint chart by §5. Permuting answers permutes scores. Train on a set-valued answer by negative log of the sum of its compatible normalized masses. Do the same for span and argument supervision. One forward evaluation, zero generative decoding. Worst-case attention time is quadratic in the connected input, span output quadratic and unrestricted relations output-sensitive in arity. Reuse unchanged encoded components only with identical contextual parents.

Compile to the evidenced relation of §IV.3. Maintain separate positive and negative support lists per grounded proposition. Join evidence by bitwise union, conjunction by (positive AND, negative OR), disjunction by (positive OR, negative AND), negation by swap. Preserve all four values. Intersect the licensed override region with affected guards and mask only the defeated support there. Maintain definitional equalities by an adjacency multigraph of supporting proofs. On loss of the last edge witness, flood the prior component, relabel resulting components by minimum canonical member, then re-intern their parent expressions. Never merge by learned similarity.

Store finite relations as reduced ordered multi-valued decision diagrams. Order variables by canonical coordinate within each version. Intern (variable, vector of value-range and child), merging identical children. Conjoin by memoized aligned descent, project private coordinates by existential OR, keep a lifting witness for each projected branch. Sum hidden probability mass separately. For a finite cyclic definition construct the conjunction of all equations over simultaneous unknowns and project only after solving. Multiple solutions remain coupled, empty support is an inconsistency. For polynomial guards over ordered reals use sign-invariant cylindrical decomposition with coefficients, discriminants and pairwise resultants, refining nullified cells by full projection and lifting at isolated real roots. Preserve roots as singleton cells, open intervals and both unbounded rays. For other functions retain graph predicates and checked enclosures. An inseparable region remains open to refinement. No guessed root establishes a hard exclusion.

MEANING stores child handles in packed offset arrays and reverse edges by parent. A new edition retracts affected supports, updates just their reference closure, then exposes the affected FactorsSince transaction including removals. A repeated declaration changes chronology and observed path but shares the semantic node when its complete determining coordinates agree. A time boundary, reopened set or parent revision can independently invalidate that node. VALUE binds directly to factor handles. A semantic change reaches the joint outcome variables, feasible action region, live guards and future label definition from that one edit. Restore the term arena, support edges, trial states and publication cursor together. An old settlement label keeps its issuance definition.

## 5. One public predictive machine

### 5.1 State and event calculus

Maintain the structural graph and one shared differentiable graph. A row denotes a source series, entity, claim, intervention or relation at a specific definition. Assign its slot by exact coordinates, including upstream series identity, publication vintage, transform, precision and clock. Initialize an unseen row from the §4 projection, role and units, plus masked empty history. A newly listed threshold on a known source immediately queries that source's distribution at the contractual rounding cells. It shares the underlying draw with every other threshold.

For \(N\) rows and \(F\) feature channels keep block-paged arrays of latest values, presence, known-time flags, times, counts and six filter banks of first and second moments and rate derivatives, each bank \(N\times F\). Inputs include touch-relative depth changes at 1, 2, 5, 10, 25 and 100 ticks, three-level quantity-weighted opposite-side microprice, signed order-flow imbalance by price, spread, prints, innovations, cross-source residuals, revisions and reported delays. Full depth remains addressable by exact price interval. An empty band differs from an unobserved band. Index the changed levels and band endpoints, subtract departed mass, add entered mass and update moments. A jump across the book uses tree range sums. Bind each learned feature to its definition and coverage.

For a valid interval \(\Delta\), set \(\lambda=\operatorname{softplus}(r)\), \(d=e^{-\lambda\Delta}\). For input \(x\) use
\[
s'=ds+(1-d)x,\qquad g'=dg+\Delta d(x-s),\quad g=\partial s/\partial\lambda.
\]
Apply also to \(x^2\). Initialize the first sample with \(s=x,g=0\). Use a separate event-index recurrence with unit step for equal-time observations and absent elapsed time. Never infer duration from a missing timestamp. Retain inputs in source order in a binary interval tree keyed by stable source ordinals. The summary of a block is an affine map and its derivative. Compose \( (a_2a_1,a_2b_1+b_2)\) and the product-rule derivatives. Use the identical dyadic tree and evaluation order in cold and online computation, including the fold over occupied prefix blocks. A correction replaces its leaf and any changed neighbor durations, recomputing \(O(F\log n)\) ancestors at fixed bank count. Preserve separate historical knowledge roots. A changed rate rebuilds its bank from retained inputs in the training domain before model transfer. A nonlinear path statistic lacking this summary requires its own exact transducer state and affected suffix evaluation.

Use a linear map of the masked row, moments, variance, temporal encoding and semantic projection into width 256. Four pre-normalized residual attention blocks, eight 32-wide heads each, shared projections across subjects, followed per block by a 1024-wide GELU residual MLP. Head scores are scaled dot products plus learned edge-type and elapsed-time biases. Keep typed incidence in both directions. Cache a segment tree of per-query triples (maximum logit, sum of rescaled exponentials, rescaled weighted value). Merge by choosing the larger maximum and rescaling both children before addition. An edited key changes its incident leaves. An edited query re-evaluates its incident keys. Recompute affected outputs layer by layer. Cost per layer is proportional to touched projections and affected attention edges plus tree paths. A genuinely global parent can change every child.

Discover additional edges by centered shared query/key projection onto 32 orthogonal directions, with eight near-bucket probes and 64 initial proposals per query. These numbers order evaluation only. Partition the complementary product by a balanced median tree on the widest coordinate, with identity breaking ties. Store coordinate extrema, exact type and maturity ranges and aggregate reachable exposure per block. Bound bilinear scores by interval multiplication and bound economic influence separately by §6. An unresolved block receives a fair turn even at low learned score. Explicit references, common sources, settlement transforms and shared resources enter directly. Never prune a possible hedge by geometric distance. An inactive relation with no certified zero effect stays in the uncertainty envelope of every affected conclusion.

### 5.2 Distribution and inverse queries

Produce one structural conditional distribution per version. Its variables in causal order are persistent regime, public innovations, arrivals and queue changes, observer responses to publicly detectable actions, resulting matches, reports, determinations and subsequent state. Draw a shared regime by a softmax over active regime nodes including innovation. Give each common causal parent one latent uniform coordinate per occurrence. Use shared parent coordinates in every child. For each child use its typed row embedding, parent values and intervention as the input to a two-layer 256-wide GELU conditional head. Output categorical logits for branches, atom masses by softmax and a continuous residual with
\[
F(x)=\sigma\left(\alpha\,\operatorname{asinh}((x-\mu)/(\alpha s))\right),
\qquad s,\alpha>0
\]
using softplus for the positive parameters. Scale logistic tails in transformed coordinates. Integrate a quantized value by endpoint differences and assign atoms with exact boundary ownership. Use positive durations via exponentiating a real draw plus explicit tied-event atoms. Model censorship and no subsequent event as distinct likelihood contributions. Never use an infinite moment without proving its existence. Apply deterministic contract and keeper transformations last. Clamp a desk intervention by replacing its decision equation, retaining the same environmental parameters. A passive fill, payout and subsequent adverse move share the same path variables.

Represent each conditional as a normalized sum node over outcomes or a measured interval integral, with product nodes over conditionally independent children. Condition evidence by multiplying its likelihood and normalizing once after eliminating hidden parents. Cache both directions on separator edges of the min-fill elimination tree, ties by coordinate. Re-evaluate messages on paths from changed factors to queried separators until equal normalized value **and** mass, scope and support. A fork places additional evidence on copy-on-write paths. A joint query eliminates the complement and retains the requested coordinates together. For finite width \(w\) and cardinality \(q\), each affected bag costs up to \(q^{w+1}\) entries, often reduced by §4 diagrams. Integrate continuous parents by interval subdivision in uniform coordinates with separated atoms and certified tail envelopes. An unidentified denominator or divergent tail keeps bounds open. A sampled path supplies a witness only for claims justified by that path.

Construct \(K\) as a union over admissible graph structures and persistent regime models. Inside each component keep shared parameter boxes, simplex constraints, calibration inequalities on joint event mass, and the hard transition support. Unidentified intervention responses range over the full compatible conditional simplex or probability measures, including adverse contact. Preserve correlated uncertainty by carrying the same parameter symbols through §6. For prospective binary event bins fixed before labels, maintain counts and cumulative forecast residuals. For bounded martingale differences of range length one, at observation count \(n>0\) use the two-sided mean radius \(\sqrt{\log(2n(n+1)/\delta_j)/(2n)}\) for stream \(j\) with summable error allocation \(\sum_j\delta_j\le\delta\). This bounds average conditional mass for the tested sequence. Transport to the next case requires an evidenced stability relation with its error added. Charge model and test selection to the allocation. Without those hypotheses widen to admissible support. Keep physical support independent of calibration confidence.

### 5.3 Train exactly the prediction that was used

Issue (knowledge root, subject definition, joint target expression, intervention, prediction, horizon rule, model, premise IDs) before any outcome. Store one path history and indexed future label triggers. Include joint pre-settlement questions, crossings, time to fill and recovery, decisions to acquire evidence and actual issuer determinations. Each trigger joins to the frozen issue, evaluates the original label expression and cites corrections. A changed edition creates a new label vintage. A query never rewrites what the desk knew. Serve native joint expressions from strategy through this same history. Keep the aggregate reward and execution statistics attached to their originating interventions. Train the public model only on the permitted projection in §IV.4.

Minimize the sum of masked negative joint log likelihoods per observed episode, including survival mass for censored observations and partition losses for semantic supervision. Marginalize unobserved variables. Give repeated projections of one outcome one joint likelihood. Where an auxiliary sample is drawn by digest-offset stratification use its recorded positive inclusion probability as the inverse weight. Never identify a counterfactual from action selection alone. Backpropagate through messages, attention, encoder and the derivative banks. Update a shadow copy by Adam with bias-corrected first and second moments, initial step \(10^{-4}\), decays 0.9 and 0.999 and denominator offset \(10^{-8}\). Persist batch identities, random draws, precision, order, parameters and moments. Correct a training example by restarting the affected training lineage at its previous optimizer checkpoint and reapplying the corrected sequence. Do this off the serving path. A replacement must pass §IV.5 and have its corresponding filters and inference state attached before transfer. Recheck every dependent region on a weight change. An unchanged parameter handle permits reuse only for unchanged inputs.

## 6. The maintained joint solve

### 6.1 Construct the columns from economics

Start at actual owned balances, working commitments and admissible controls. Expand a protocol transition by unifying its typed inputs with the resource and opportunity indexes, including subscriptions, inquiry and deliberate inaction. Introduce a variable for every free quantity, price, order type, venue instruction, activation predicate and time. Split first at legal discontinuities, tick and lot boundaries, expiry and fee tiers. Carry remaining continuous ranges symbolically. Attach each response edge to the earliest information set distinguishing it. Reuse a decision variable across observationally identical prefixes with the same remembered choices. Never split by hidden fill, future settlement or adversarial parameter. Optimize the price paid for information by subtracting it at acquisition and branching only after delivery. Carry the delay and all orders alive during it.

A pure column is a complete causal contingent program with its own reachable resource proof. Store it as a DAG merging nodes only on equal continuation behavior, including latent information and residual rights. Enumerate in a fair prefix tree by refining one free action, quantity, timing or response predicate. Factor subtrees by independent coordinates. Use a shared node for the unchanged incumbent suffix. A newly introduced action creates a new branch at each applicable information class. The initial feasible column is the legally required residual behavior plus hold when feasible. Preserve an actual outstanding incumbent, including emergency actions.

For a finite tree with perfect recall use realization weights \(x_{\emptyset}=1,\ x\ge0,\ \sum_a x_{ha}=x_{\mathrm{parent}(h)}\) at each information set. Here \(ha\) denotes a decision sequence, excluding chance probabilities. Under persistent law \(\theta\) multiply chance probabilities conditional on earlier interventions down each path. A terminal coefficient is that product times net log gain plus continuation, with elapsed time carried in a parallel vector. Include any action-dependent selection in the product. Evaluate wealth for the complete path **before** expectation. Unobserved resource uncertainty constrains every possible path. This is linear in realization weights when those coefficients are fixed.

Use the full-program column master for indivisible bundles, contingent coupling and correlated choices. At trial rate \(\rho\), a regenerative episode gives column entries \(A_{\theta j}=\mathbb E_\theta[G_j-\rho T_j]\), \(D_{\theta j}=J_\theta(j)-J_\theta(\mathrm{hold})\), plus inherited rows from §3. Solve
\[
\max z,\quad \sum_j u_j=1,\quad u_j\ge0,\quad
\sum_j A_{\theta j}u_j\ge z,\quad
\sum_j B_{kj}u_j\ge b_k .
\]
Rows \(B\) include conditional promises multiplied by reach and applicable linear obligations. Hard constraints are checked on each column with positive mass, never averaged. Allow mixtures only when the mandate permits the recorded private draw, with the actual information and opponent response to the draw modeled. Draw once at the certified randomization point and carry the resulting commitments. Otherwise enforce binary selection and branch on fractional choices. If disclosing a mixture changes the response kernel, partition the mixture domain and evaluate the resulting nonlinear response jointly. For a fixed optimal rate impose all rate rows at zero and maximize the minimum \(D\) subject to the same obligations. Apply §I ties.

With uniformly positive bounded mean duration and finite expected gain the robust rate is the root of the optimized minimum gain minus rate times duration. Bisect a proved sign bracket, tightening its lower endpoint with any certified incumbent ratio. For general continuing dynamics enumerate finite controller graphs with observation-labeled updates. For each finite Markov realization and law solve reachable recurrent classes by stationary flow, transient hitting weights by linear equations, and evaluate each class by its gain/time ratio before weighting. Use the bias equations of §3 on closed regions, including transient entry costs. Keep the full history policy domain outside those controllers in the outer bound. For horizon \(t\) retain paired residuals under §I. A truncation gives an infinite-horizon bound only with a verified tail, regeneration or invariant potential witness. Without it the continuing problem stays open.

### 6.2 Solve, separate, repair

1. Build a restricted master with incumbent columns and witnessed law rows. Keep sparse columns and row incidence, exact rational LU with permutation vectors and product-form pivot updates. Start phase I with artificial violations and minimize their sum. A positive restricted minimum needs full pricing before proving infeasibility. Use Bland ordering by stable identity for entering and minimum-ratio ties. Refactor at a fill cost exceeding a fresh sparse factorization. For nonrational coefficients use outward rational inner and outer masters, refine ambiguous comparisons, check witnesses against the original expressions.
2. Separate nature against the **whole** candidate. Eliminate finite hidden variables by §5, carrying shared law parameters as symbolic coefficients. On each parameter box use simplex propagation, interval products, monotone endpoint evaluation and polynomial sign cells. Split the widest normalized unresolved dimension, placing a boundary atom in its own cell. Add each violating feasible law. A lower bound over all boxes proves the row. Keep disagreement between a relaxation and a realizable law as a gap. A restricted master missing both rows and columns supplies neither global bound by itself.
3. Price program regions using the row duals. For each reachable branch bound remaining gain by optimistic executable receipts plus a continuation upper envelope, costs by enforceable minima, and shared use by the resource relaxation. For a linear resource relaxation \(Ry\le c\), any \(\lambda\ge0\) gives the upper bound \(\lambda^\top c+\sup_y(f(y)-\lambda^\top Ry)\). Minimize that bound using the master prices, retaining genuine coupling until certified. Eliminate variables in min-fill order, combining on common separators. Sum over chance before maximizing an action that cannot see its realization. Branch on common decisions when elimination would reveal hidden information. Integral master nodes branch into disjoint integer ranges. Add a positive reduced-cost column or retain a proved region upper bound. Two incremental gain vectors \((2,-1),(-1,2)\) can together guarantee 1 under additive premises even while each alone loses under one law. Search joint bundles.
4. Check the primal by the exact transition kernel and full law separation after every improvement. Emit a certified feasible improvement as soon as §3 and §I allow. Bound all remaining columns by the dual plus the maximum omitted positive reduced cost for the unit convexity row, provided all other dual constraints and node restrictions are accounted for. Combine sibling upper bounds by maximum. Certify optimality only when the global outer bound meets the feasible witness. Interleave one oldest unresolved region after each highest-gap expansion. Interrupt between bounded expansions and within large bag kernels by saved cursor.
5. On an edit subtract old contributions and insert new ones. A right-hand edit changes \(x_B=B^{-1}b\), a cost edit changes \(y=B^{-T}c_B\), a basis edit requires re-solving both. Use sparse triangular reach, dual simplex to repair primal violations with dual feasibility, primal simplex for the converse and phase I if both fail. Restore split regions on lost bound premises. Recheck all affected primal, dual and separation proofs. Leave an unaffected serving region installed. A basis solve touches its reached nonzeros, potentially the entire factorization. No timing budget licenses a false optimum.

### 6.3 Price the change before it arrives

Freeze each solved basis over its parameter region. For fixed \(B\) and affine \(b,c\), store inequalities \(B^{-1}b\ge0,\ c_N-N^\top B^{-T}c_B\le0\) with branch, law, tail and omitted-column certificates. Each inequality is a maintained slack with reverse incidence to its input words. A coordinate edit changes just its incident slacks. For changing basis entries retain the determinant sign and adjugate inequalities on each nonsingular cell, or re-factor locally. Crossing a singularity withdraws the basis claim. A still feasible incumbent has its own guard.

For a full-fill binary ticket of quantity \(q>0\), total incremental costs \(C\), cash proceeds \(R\) and required log improvement \(g\) over reference wealth \(W>0\), solve \(W+R-C-pq\ge We^g\) backwards for \(p\le(R-C-W(e^g-1))/q\). Round inward to the legal tick and check strictness. With random outcomes evaluate the common-law log expression per branch, isolate a monotone threshold by tick bisection only after proving monotonicity including selection, fill dependence, release and future options. Otherwise split at every supported regime and maintain the resulting union of guard cells. Index endpoints by source coordinate. Time, quote and funding changes activate these same compiled regions directly. This removes the full solver from their exercise path.

## 7. From a solution to actual bytes

### 7.1 Compile the reachable program

For each causal policy node generate the product of its protocol state, reachable obligation state and remaining eligibility. Split on overlapping guards, with residual children for rejection, partial outcome, delayed observation and simultaneous arrivals. Quotient two nodes only after partition refinement by equal observable instructions, timed guards, postings and successor classes for every event. Preserve protocol counters as registers. Induction over a finite invariant proves repeated exercise. An unproved recurrence stays under the general exact transition check. A bounded image may consume a proved prefix only when its residual has a funded safe successor covering an arbitrary delay before replacement.

~~~text
Image  = (generation, predecessors, activation_set, base_reads, input_layout,
          code, constants, templates, state_table, reverse_index, proof)
Entry  = (occurrence_class, state, first_instruction, scratch_words, cost_bound)
Op     = Load(slot,field,dst) | Constant(index,dst) | Compare(x,y,predicate,dst)
       | Add(x,y,dst) | Multiply(x,y,dst) | DivRound(x,y,rule,dst)
       | Branch(predicate,yes,no) | Check(version,range,fail)
       | Post(row,amount) | Advance(state) | Patch(template,field,value)
       | Commit(slot,success,failure) | Emit(channel,template) | End(reason)
~~~

Lower guards to single-assignment blocks. Deduplicate identical input reads, constant-fold exact terms, interval-propagate register ranges, fold common predicate prefixes and sort branches by the policy's certified priority. Distinguish decision priority from input arrival order. Use a read-only packed array of 16-byte instructions (four 32-bit words, opcode followed by three operands, extended tuples in constant pool). Compile each basic block by concatenating architecture-specific verified instruction templates. Branches within a dispatch go forward. Each queued successor begins a new finite dispatch. Verify operand types, register initialization, jump targets, fixed scratch size, nonaliasing patch ranges, exact arithmetic and that every emission is dominated by successful admission. Decode the generated bytes against the templates and proof before setting executable permissions. Retain a portable exact interpreter for reconstruction. Native and interpreted effects must coincide.

Load reads the identified coherent value. Arithmetic returns the unique checked result or exits to invalidation on range failure. Branch selects exactly one successor. Post, Advance and Patch stage private changes. Commit compares the live generation, all read guards, occurrence uniqueness and spend state, runs the specialized §VI proof, persists the identifying bytes and successor rights and linearizes once under the admission owner. Failure discards scratch. Emit accepts only the committed matching intent with current wire authority. End records the terminal disposition. No heap, name lookup, certificate search, account RPC or history traversal occurs in the compiled dispatch. Terminal reasons retain the failed comparison operands.

Use per-slot reverse arrays, endpoint-sorted guard lists and a timer heap. Binary search the old and new values and visit all crossed endpoints in native order plus subscribed level, path and equality predicates. A transition can cross both boundaries even with a false final guard. Feed every occurrence to the automaton and check continuing validity before send. A market-only edit requires neither a new decision record from strategy nor a custody change to trigger evaluation. A whole-set replacement that revokes many grants first increments the shared scope fence in one word. Rebuilding affected children is asynchronous. Cost is the endpoint search plus delivered occurrences, executed instructions, touched posting rows and emitted bytes.

### 7.2 Own the money through the uncertainty

EXEC holds the sole mutable ledger per fenced resource shard. Partition spend rights by checked transfer postings. A cross-shard plan escrows rights first in canonical resource order, persists an all-participants commit with unique transaction identity and issues one exercise capability to the executing shard. Until resolved, locked rights are unavailable on every shard. Avoid a network round trip at exercise by placing the complete reachable budget at one admission owner in advance. A materially beneficial new allocation competes for a new transfer. The optimizer cannot spend by editing a forecast balance.

Store by intent (rights vector, native identity, bytes digest, sent prefix, accepted quantity, cumulative fills, cumulative fees, cancel latch, possible remaining effects, settlement lots). At each keeper event intersect prior possible states with evidenced successors, extend on genuinely new events and compute the new worst reachable obligation over the joint residual. Use immutable event identity for deduplication. Corrections reverse the cited posting in the accounting lineage and apply the replacement once. A shortfall immediately fences affected rights. Release only the difference proved unused across every remaining path. An acknowledgment can establish an order, a cancellation request can race a fill, and cancellation confirmation still needs coverage of earlier executions. During PendingAck latch cancel-on-ack and use the earliest legal cancel identity. Opposite triggers see both old and new commitments. Never credit an expected sale to fund an earlier buy.

Pre-open authenticated sessions. Bind native route, field offsets, nonce source, size and sequence allocation, signature method, quota and clock bound during preparation. Patch variable bytes, sign the final payload, and revalidate at the last reversible instant including uncertainty and bounded processing through transport admission. Persist intent before any possible emission. On expiry after commit record definitive zero-write evidence before undoing a reservation. If emission is uncertain preserve every plausible effect. Submit nonblocking vectored writes through independent per-connection queues, record consumed offsets and resume only the remaining bytes under the TLS API's retry contract. A protocol requiring uninterrupted framing owns that connection through completion or abort. Siblings on other connections proceed. Resolve ambiguous retry by native idempotency and keeper reconciliation. Timestamp eligibility, first syscall, TLS acceptance, first and last hardware transmit, acknowledgment, fill and release separately. A missing hardware witness leaves wire timing unestablished.

## 8. Persistence and uninterrupted transfer

Use append-only owner logs on preallocated NVMe extents with 4 KiB alignment, a copy-on-write B+ tree page directory and two alternating superblocks. Encode record lengths, schema, epoch, ordinal, predecessor hash, source parents, payload hash, body and a trailing length and checksum. Hash canonical bytes with SHA-256 and verify bytes on deduplication. Store large immutable bodies separately before exposing their references. A torn final record has no commit. Preserve its evidence, seal the damaged extent and continue with a new extent and higher physical sequence. A hole inside committed history fences that domain. Never silently skip an interior corruption.

1. Reserve ordinal ranges durably. Write data and a commit marker identifying the exact member hashes. Force the dependency order by durable writes with O_DSYNC or completed fdatasync barriers. Use independent queues per authority. For immediate custody use a dedicated polled queue with power-loss-protected persistent media and durable completion. A device without a defensible durability acknowledgment fails admission for that role. The critical record includes the evidence needed to audit an action even when the archive is behind.
2. For each domain requiring survival of one machine loss keep three independent replicas, one fenced writer and a two-replica durable majority. Elect by monotonically persisted term and log freshness, require predecessor agreement and commit a current-term entry before granting new authority. Committed prefixes survive quorum intersection and the election rule. Fence the former sender through enforceable exclusive connection authority or independently expiring hardware-enforced leases plus clock uncertainty before transfer. A vote alone cannot stop an isolated sender. Keep consensus off per-tick reads. Include any required replicated persistence in physical timing.
3. Seal dirty pages on a separate writer. Write a new root with the full §VIII state, complete source coordinates, model and executable identities and successor offsets. Flush pages and directory before publishing the next checksummed superblock. Pin previous roots until retention and handover conditions hold. Keep raw segments and the exact release for cold replay. Bound live work by dirty pages, indexed state size and the retained successor interval. Maintain an already attached standby. Set the seal interval by measured peak change bytes per second, catch-up throughput and recovery budget. For suffix size \(S\), repair throughput \(r\) and incoming rate \(a\), catch-up needs at least \(S/(r-a)\) when \(r>a\). Enforce a service lower bound and arrival upper bound before claiming a recovery upper bound. With \(r\le a\) attach a later coherent root and restore capacity. Repeating a historic scan cannot recover.
4. On restart select the newest intact committed superblock compatible with the authorized lineage, map its pinned pages, subscribe at next exclusive, verify the first link and apply complete transactions through the attached live boundary. Restore all outstanding liabilities and reconcile unknown emissions first. Validate the dependency closure of each restored policy and independently re-arm valid domains. A missing path statistic requires an intact sibling copy or repaired projection. Never manufacture it from a current marginal.
5. For schema evolution map old pages through a total versioned conversion with a simulation proof for subsequent operations. Dual-run the candidate with spend disabled and compare causal results through a chosen successor barrier. Persist the last predecessor rights, pending writes, reservations and release evidence. Drain or explicitly transfer each socket identity, fence the old generation, then install the new root with a single writer epoch. Rollback requires the inverse simulation over the actual intervening events or a compatible forward recovery. An old executable never reclaims an old balance. The active release remains responsible until authority moves.

## 9. Composition checks

**Trace one crossing.** Suppose a legally atomic two-claim package pays exactly 100 units in every admitted world. Costs are 1 and price is 98. With 100 free units, simultaneous all-or-none purchase debits 99 and leaves 1. At payment the balance becomes 101. Guaranteed gain is 1 only with the stated settlement, costs, funding and availability. The conservative strict entry threshold is price below 99 before any additional continuation cost. If holding or an alternate use produces better growth through release, the package can still lose the joint comparison. Separate orders require a proof for each one-sided fill and its residual. Neither the package promise nor the 100 payment can fund a second concurrent purchase.

The authoritative clause establishes the joint payout diagram. The public model supplies timing, impact and fill laws. The portfolio basis and competing continuation determine the region actually authorized. A quote crossing that region reads the current source and companion versions, changes the residual rights once and emits the bound bytes. A reversal after a partial write preserves the pending liability. A changed settlement source revokes the affected certificate before re-reading and retains all existing obligations. A late attachment at any preceding boundary must give the same successor and reconciliation. The accountable chain is source bytes → immutable record → codec assertion → indexed state → governing relation → checked policy → exclusive exercise → encoded intent → actual transmission → keeper posting. Every arrow carries identity and time. The entire chain pertains to this action.

**Account for the hot path.** For each switch count changed source words, levels, crossings, guard instructions, read-set words, ledger rows, persistent bytes and transport bytes. For each parallel branch add serial times and join by maximum at actual synchronization. Include scheduling delay, loss, retries and contention. Attribute latency from physical ingress through executable authority and physical egress. Never sum marginal percentiles as an end-to-end percentile. Report sub-second through sub-millisecond maintenance and sub-50 µs p99.9 contingent wire performance on sustained populated traffic under the full obligations of §VII. A zero-column cycle, hypothetical transmission or incomplete comparison supplies no passing measurement.

**Critical independence.** With source, right, policy and clock pages resident, the crossing above reads no catalog process, separate forecast service, strategic optimizer, archival frontier or unrelated account. Stopping any of these advances time and may eventually invalidate a named premise. It cannot otherwise change the branch. Conversely a change to any required premise must reach its local fence even when strategy is stopped. A fresh read, an unchanged old read and a gap are three distinct cases. Prove this with the same source history under reordered unrelated work, interrupted optimization, replay and handover.

## 10. Decisions recovered and limits of the construction

These anchors identify design decisions, including plans that never entered a live binary. Their implementation status conveys no authority. The equations, initial model dimensions, machine placement, storage format and inherited promise rule above are the design choices of this constitution where earlier plans left a choice.

| Record | Consequence |
|---|---|
| Dec 3 Pi side `bdec21be`, rational master discussion | Keep distinguishable coefficients such as \(1\pm10^{-20}\) exact across basis reuse. Split independent disjunctions before multiplying worlds. |
| Dec 7 agy `7c5dbcd2`, file-by-file architecture plan, and Dec 8 Codex `01a2514e` | Preserve the end-to-end composition proof and the distinctions between commitment, physical emission and effect. |
| Dec 12 Pi `01a26925` and Dec 13 Liesma discussion in `session2.md` | Solve thresholds backwards and change owned state in place. |
| Dec 14 Pili agy `3f1600f6`, responses 45 and 108 | Direct synchronized reads, compiled parametric reactions, independent recording and FactorsSince. |
| Dec 14 Mouhoun `2a47537b` and Alkaid `1e00541f` | Issue the planned native joint pre-settlement questions into history. Retain inclusion probabilities for prospective supervision. |
| Dec 15 Pili to Sirius `01a2780c-98a6`, latent neighborhood and horizons plans | Bind upstream series, precision, ordered filters, shared geometry and direct joint queries. |
| agy `fc2164a3` and Dec 15 Pi side `3bee02e0` | Preserve cancellation before acknowledgment and independent custody progress under blocked writes. |

The behavioral quotient is the semantic minimum. No computable finite canonical minimizer is assumed for arbitrary programs. Structural sharing with checked equivalence is a conservative refinement. A finite exact diagram, a fixed basis region and an invariant controller eliminate repeated work under their stated hypotheses. Arbitrary high-width interactions, unbounded memory policies and discontinuous endogenous responses admit no general latency or convergence certificate here. Unrestricted evidence also leaves genuinely unidentified causal effects. The desk retains these alternatives, reports bounds and tests the achievable frontier. It cannot claim a universal optimum from a finite search, infer an intervention effect from an unsupported analogy or promise a physical deadline shorter than the required durable path. The repeated 100× floor is an operating ambition measured by reconciled outcomes.

---

# Binding definitions and conformance clauses

## I. Mandate and economic objective

### I.1 Universe, authority and score

Compound the full balances attested by every connected keeper repeatedly by **at least 100×** as an operational floor within an unbounded multiscale trajectory. Preserve the entire reachable global information universe and every legally executable contract, asset, venue, route, authority and capital rail, including future ones. Observability, interpretability, legal eligibility, deliverability and available funding are separate predicates. An observation anywhere can change an action anywhere. An observable instrument without execution entitlement supplies evidence and has zero executable size on that route. Its economic relatives remain eligible.

Owen alone changes the mandate. Apply actual permissions, conduct rules, account limits, segregations, encumbrances, margin and loss bounds. There is no additional allocation ceiling. Exercise qualifying actions through ordinary custody without renewed permission. Maintain every obligation and cumulative loss through owner, machine, code and tape changes. A prohibition on new risk leaves authorized cancellation, reconciliation and feasible protection active.

Fix a reporting numeraire, reference instant and causal conversion convention for a comparison. Keep every native balance. Let \(W_s^\pi(v)\) be wealth at time \(v\) along a path from state \(s\) under policy \(\pi\), after actual or modeled postings as appropriate. Value remaining endowments and liabilities jointly at feasible net conversion and liquidation terms, respecting depth once, settlement dates, exit costs, transfer rights and encumbrance. Carry nonliquidatable claims and their delivery schedules in the successor. Use certified lower and upper valuations when realization depends on the continuation. A scalar mark confers no funding. Fix the same valuation functional on all branches. If a component is carried into continuation, debit its boundary valuation from subsequent gain so each flow contributes once.

Unitize external subscriptions and redemptions at their attested instants. Split a gain interval at external flows and sum \(\log(W_{\rm end^-}/W_{\rm start^+})\) over its flow-free pieces. Use exactly paired before and after values, including any same-time economic postings in their authoritative order. Internal transfers and principal returns are economic state transitions, never deposits. A positive base is required. Zero wealth is ruin with log value \(-\infty\). Negative or insolvent paths violate admission. A fresh deposit cannot erase ruin, losses or exposure. Keep unresolved valuations as bounds and native amounts until established.

Score realized performance separately from path valuation. Compute native net cash from reconciled postings, remove external flows and internal principal movement, match disposed principal to its basis, accrue financing and costs once and retain all unrecovered basis, liabilities and incomplete-trade losses. Recognize conversion gains at actual exchange and settlement. Use matched inter-account eliminations and a single denominator including idle, locked and unpaired capital. Report open exposure and unreconciled amounts beside cash. A realized multiple requires reconciled proceeds net of principal, costs and losses with outstanding adverse obligations provided for. Never credit predicted liquidation, promised rebates, deposits or borrowed principal as realized profit. Report successive first passage times of each additional factor of 100 on the flow-adjusted reconciled index from inception, elapsed periods between them, drawdowns, net cash per elapsed hour and open recovery schedules. A probability of hitting a target and an observed crossing are distinct claims.

### I.2 Decision problem

For each coherent information state \(s_t\) (§§II–III), let \(\Gamma_s\) be the nonempty set of compatible joint histories and admissible future trajectories, including resolutions of open terms, desk interventions, partial executions and keeper transitions. A law \(P\in K_s\) is a **causal environment** assigning joint conditional kernels to observable histories and admissible interventions, with support in \(\Gamma_s\). \(P^\pi\) denotes its induced trajectory law. Keep dependence across time, counterparties, actions, claims and markets, including latent regime, endogenous liquidity response and what an execution reveals. Zero probability never removes a hard path. Empty or contradictory support fails locally and triggers premise repair. Empty predictive support supplies no statistical certificate.

Let \(\Pi_f(s)\) consist of all measurable nonanticipating policies on attainable information histories with perfect recall, including randomized policies with recorded randomness independent of unavailable facts. Equal information requires equal action distributions, including across hidden laws. Every possible exercised branch must satisfy §VI at every prefix and preserve existing obligations. No fill, partial fill and adverse selection are environment outcomes. An agent cannot choose them. Require nonexplosive time advance for continuing policies. Collapse genuinely instantaneous internal steps into a terminating transition with all intermediate funding checks.

For the flow-adjusted net log change \(G\), maximize

\[
r_s(\pi)=\inf_{P\in K_s}\liminf_{T\to\infty}
\frac{\mathbb E_{P^\pi}[G^\pi_{t:t+T}\mid s]}{T},
\qquad r_s^*=\sup_{\pi\in\Pi_f(s)}r_s(\pi).
\]

Compare from the same facts, mandate, reservations, pending actions, clock and capital. The hold policy \(b\) incurs all existing obligations, carry, maintenance, expiry and required protective actions. It initiates no discretionary deployment during the decision interval. Preserve an already executing incumbent as a separate comparator. Use one common future wall time \(u\), and the same admissible continuation rule \(c\) from each successor. Define

\[
J_P(\pi)=\mathbb E_{P^\pi}[G^\pi_{t:u}+V_P^c(s^\pi_u,u)\mid s_t],
\quad D_P(\pi,b)=J_P(\pi)-J_P(b),\quad
d(\pi,b)=\inf_{P\in K_s}D_P(\pi,b).
\]

The continuation carries all remaining options, knowledge, future arrivals, clocks, exposure and funding locations. Compute \(V_P^c\) in net log units relative to the same reference wealth and time by extending both paths with \(c\) to common future dates and subtracting the same reference gain. Use a certified relative bias when the differences converge. Otherwise retain the paired horizon-indexed differences with bounds on the residual tail. Use their lower limit for guaranteed continuation comparisons, taking differences before limits to avoid subtracting infinities. A finite calculation must include its terminal residual certificate. An unresolved tail keeps the comparison open. A common \(P\) can supply different responses to different interventions. Conditioning subsequent choices on the hidden identity of \(P\) is forbidden.

**Selection rule.** Restrict every replacement to §3's inherited feasible set. Maximize the continuing rate first. Among rate optima maximize guaranteed continuation advantage against hold. Preserve the nondominated frontier and converging bounds if a supremum is unattained. Prefer the serving policy on exact ties to avoid paid churn. For other exact ties select smaller worst committed exposure, then earlier guaranteed release under componentwise dominance, then canonical policy bytes among remaining tied finite candidates. Count waiting, reinvestment and concurrent occupation once on the common clock. A one-time improvement matters even with equal limiting rates.

A publication carries three independently checked quantities.

| Claim | Required certificate |
|---|---|
| Policy performance | Lower and upper enclosures of the actual policy's robust rate and funded continuation, with common domain and clock |
| Replacement | A same-law difference bound relative to hold and the feasible joint incumbent being displaced, including replacement costs and residual consequences |
| Optimality | An attainable lower witness and an upper bound covering every admissible competitor, with residual gap and outstanding separation regions |

Score every comparison under §3. A strict improvement in the governing rate qualifies. At equal rate require strict improvement in the secondary objective before displacing a feasible incumbent. Compare against hold whenever it is a feasible deviation. Report the original hold comparison even if continuation promises now prohibit that deviation. Mandatory protective actions retain precedence. A finite prefix leaves the limiting rate unchanged when expected gain and delay effects divided by elapsed time vanish for every persistent law and the same regenerative continuation follows. Refine ambiguous comparisons while valid authority serves. A completed hold requires proof over the entire feasible set.

**Decision certificates at a finite stopping time.** Keep the incumbent as a feasible option when it still qualifies. Use a strictly better lower guarantee against a proved upper bound of the comparator or an exact coupled difference proof. The former compares enclosures of the **same objective**. For example, under two persistent laws let the incumbent conditional log values be \((0,10)\) and the candidate's \((1,9)\), in common scaled units. The worst score rises from 0 to 1 while the worst paired difference is \(-1\). This proves maximin improvement alone. Conversely \((1,11)\) improves the incumbent by 1 under each law even though the marginal ranges overlap. Carry both facts into publication. During search a proved strict improvement in the governing lexicographic objective also qualifies without claiming paired dominance. Compare certified feasible **joint** policies. No solver finishing first may reserve against a policy outside this ordering.

For histories without a finite relative bias, normalize a paired extension through wall date \(v\) by the same reference on both branches. Define its continuation difference as the lower limit of the paired expected post-\(u\) net log increments as \(v\to\infty\), keeping \(P\) fixed. Include \(G_{t:u}\) once. This definition applies when each finite expected difference exists. A comparison requiring an undefined extended-real subtraction has no certificate until integrability, dominance or a direct pathwise comparison resolves it. A truncation supplies a lower bound only with a proved tail lower bound uniform over the remaining allowed continuations and laws. Bundle the reference date, continuation rule, boundary convention and terminal proof with each comparator. A rule cannot end its comparison just before its next liability.

### I.3 Economic reductions and recycling

A reduction must carry evidence for its hypotheses and a lift back to the original policy.

* For a Markov sufficient state and a fixed law with normalized occupation measure, positive elapsed time, reachable recurrent classes and bounded or transversally vanishing bias, check in expectation \(g+P h-h\le\rho\,\mathbb E\Delta t\) for every feasible action for an upper certificate. Reverse the inequality on the proposed policy under every admissible law for a lower certificate. Retain initial and final bias terms on finite prefixes. Verify wall-time conversion, including unfinished sojourns. Use per-class reachable bounds when recurrence differs. A per-state adversary requires proven rectangularity. Otherwise keep persistent laws through the trajectory and solve on information histories.
* For genuine regenerative competing arrivals with intensities \(\alpha_j\), conditional mean log gains \(g_j\) and occupations \(\tau_j\), solve \(\rho=\sum_j\alpha_j[g_j-\rho\tau_j]_+\) only under the independent competing-cycle model. Include common shocks and simultaneous responses in joint transitions. Never add overlapping durations or independent expected log gains of legs sharing wealth.
* Derive \(\lambda_{p,t}\) from the funded value of an additional usable unit at pool \(p\) and date \(t\). Use exact dual prices on a valid convex formulation and directional finite differences with certified intervals across indivisibilities. Price an exit, tranche, carry trade, physical or synthetic migration by its complete successor. Include destination time, source scarcity, liquidity decay, fees, transit risk and redeployment. A negative standalone sale may unlock a superior joint sequence. Shadow terms already represented in continuation cannot be charged twice.
* Retain a release measure per lot and pool \(\sum_i q_i\delta_{\tau_i}\), where \(\tau_i\) is elapsed time from encumbrance to attested reusability of each increment. Carry unreleased quantity separately. Integrate occupied principal over time for capital-time. A release earlier than settlement enters the first feasible successor. Reprice recycling immediately.
* An optional observation, inquiry, training step or computation competes as a funded policy including time, lost depth, quota and price. Its gross information value allows ignoring the result. For a bracket whose lower endpoint is achievable without further information and whose upper covers **all informed recourse** relative to the same hold, \(0\le {\rm VoI}\le [U]_+-[L]_+\). The gap of a solver on the uninformed problem alone cannot supply that upper bound. Pay only for proved net improvement over the feasible alternative. Under positive convex wealth and the corresponding posterior experiment use the expected funded Bregman regret bounded by mutual information. Mandatory evidence, safety and conservation work are feasibility obligations.

## II. One world, independent progress

### II.1 Canonical realization

A world history \(w\in\mathcal W\) records the actual mechanisms, occurrences and knowledge available over time. The information state retains alternatives among indistinguishable histories. The update alphabet \(\mathcal T\) includes every declaration, amendment, withdrawal, discovery, event, clock transition, observation, proof, intervention, result and correction. An inadmissible update produces a typed refusal with its reason and leaves the economic state intact. This makes differences of admissibility observable.

The generating query is the law of the desk's balances, rights, obligations and usable capital through time under every funded policy. \(\mathcal Q\) includes each premise, constituent relation, counterfactual, admissibility decision, economic bound and evidence assertion needed to answer or audit it. Define

\[
w\sim w'\ \Longleftrightarrow\
\forall a\in\mathcal T^*,\ \forall q\in\mathcal Q,\quad
q(T^*(w,a))=q(T^*(w',a)),\qquad Z^*=\mathcal W/{\sim}.
\]

The empty continuation enforces present fidelity. Prefixing any update proves right congruence, hence \(T_Z([w],u)=[T(w,u)]\) and \(q_Z([w])=q(w)\) are well defined. Every faithful equivariant encoding factors uniquely onto this quotient by sending each reachable code to the class of its histories. Use this criterion for deletion, sharing, caching, aggregation, modeling and migration. A proposed sufficient statistic must give both the read function and the update function preserving these equations for every permitted future. Equal price, equal terminal payoff or equal network output today proves none of these alone.

The economic representation identifies exactly equivalent states. Keep original evidence, clocks, provenance and operational addresses in an attached witness store. Re-encoding or renaming with the same identity judgments and semantics must commute with updates. A spelling that changes instructions, conduct or executable bytes has a protocol effect and must be preserved at that boundary. Learned geometry cannot replace an exact distinguishing coordinate. Resolve equality by checked normalization or a two-way equivalence witness. Unproved candidates retain separate identities and a live equivalence question. Never mint extra liquidity from unresolved aliasing.

### II.2 Domain algebra

Throughout, ordered tuples are products, `|` denotes a disjoint sum, `Map<K,V>` a persistent finite map at a publication, `Set` an extensional set, `Seq` an ordered sequence and `Rel<X,Y>` a possibly symbolic set of admissible pairs. Quantified domains can be unbounded. Infinite paths use compatible finite prefixes and declared limiting conditions. A `Ref<T>` is a typed immutable content reference. A `Key<T>` names a continuing entity, a `Rev<T>` one version. Distinct type parameters cannot be interchanged.

| Object and sufficient value | Identity, transition and invariant |
|---|---|
| Party = legal person or deployed mechanism | Person by established legal identity, mechanism by governing source and deployment. Registry strings are claims. Roles derive from terms. |
| Source = issuer × lineage. Edition = bytes × publication × effective interval. Passage = edition × exact span | SHA-256 identifies the bytes. An issuer's reissue can change force or interval with identical bytes. Preserve publication identity, span coordinates including page, time or spatial region, precedence and withdrawal lineage. |
| Agreement = constituting authority × role bindings × effective interval. Term = agreement × passage × role relation × program | Bind rights and duties, permissions, powers and subjections, immunities and finality to the party empowered to set them. Amend by effective succession. Distinguish multiple relations in one passage by their bindings. |
| Quantity = dimensioned path on a named clock. Report = publisher assertion. Determination = exercise of a power | Quantities coincide on proof of equality in every admissible history under extension. Preserve measurement, first report, revisions, preliminary and final exercise separately. A correction requires an authorized successor. |
| Asset = issuer or obligor × unit. Instrument = transferable agreement with obligor and specification | Offsetting defines fungibility. A position belongs to an instrument in an account. Claim equivalence supplies no clearing credit. Maintain transformations, splits, migrations and delivery rights. |
| Venue = rulebook. Protocol = prescribed matching procedure. Listing = venue × instrument × admission interval | Preserve trading hours, grid, order forms, priority, matching, atomicity, status, limits and fee class. A bilateral agreement can establish a route directly. Reopening creates fresh authority. |
| Interest = protocol × listing × native offer or level × lifetime | Side, quantity, addressees, price, conditions, priority and remaining origin capacity change by ordered operations. An RFQ request, its quotes, acceptance and match are separate occurrences. |
| Account = keeper agreement. Pool = keeper × coverage × admission and maintenance rules | Keep every stated balance scope and its overlap map, positions, segregations, restrictions and reserves. Account views of one asset share one economic quantity. |
| Route = ordered agreement path from account through clearing and back. Rail = endpoint agreements × asset mapping × governing terms | Preserve all passes, denominations, grids, fees, limits, finality and transit. Recheck on amendment. A route is usable only with current entitlements. |
| Occurrence = originating authority × epoch × native occurrence key × role | A match has public print and private allocations with causal links. Desk actions have durable keys. Orders and transfers bind desk keys to counterparty identities. Separate observations can evidence one occurrence. Corrections reference the original explicitly. |
| Posting = keeper × account scope × occurrence × term × leg × posting revision | One causing input and one term per atomic entry. Represent compound statements by attested decompositions. Corrections post deltas exactly once. A keeper assertion and its independent explanation remain separately testable. |
| Claim = \(\omega\mapsto\mathcal C(\omega)\subseteq\mathrm{Flows}\) | A flow maps date, payer, receiver, pool and asset to a signed quantity. Equality requires the same correspondence under all continuations including intermediate obligations. Preserve shared choices across claims. |
| Scope = predicate over entities, authorities, paths and time | Identity includes population definition and covered versions. Maintain positive and negative witnesses, membership and boundary transitions. Certificates depend on a particular read set. |
| Constraint = proposition × force × stratum × scope × evidence × validity. Law = causal kernel family × coverage × calibration | Publicly established restrictions determine \(\Gamma\). Credal uncertainty, reader error and calibrated predictions shape \(K\). Changes retract dependent conclusions. |
| Action = authorized intervention with contingent consequences. Policy = information histories to distributions over enabled actions | A policy's economic identity is its reachable behavior including timing, residual resources and recourse. Publication and consumption identities remain distinct (§VII). |
| Certificate = subject × domain × premises × proof × validity | Equal certified statements can have different proof witnesses. Invalidation follows the premises of each witness. An alternate valid proof may sustain the same conclusion. |

Use signed reduced rationals with positive denominators, unique zero, explicit dimensions, unit conversions, precision and rounding direction including ties. A typed amount program composes constants, references, arithmetic, guarded division, comparison, choices, time, measures, path operators, aggregation over proved populations, quantification and rounding. A claim program adds conditional flows, summation, scaling, joint products, precedence, exercise and empowered choice. Recurrence needs a well-founded evaluation or a certified fixed-point semantics. New rules enter as source-bound compositions with a totality, domain and coverage proof. Compile data to typed operations before use. A missing tier, zero divisor or inconsistent dimension rejects the affected binding.

### II.3 Sole transition authority

Attribute an occurrence to its actual mechanism. Its own coordinate is the quotient by the equivalence generated by moves of the other mechanisms. Every reading changed only by this mechanism factors through that coordinate. Joint injectivity is required. If two writers appear to set one fact, separate their assertions and give the rule resolving them one owner. If an actual transition is indivisible, own it jointly as **one** keyed transition. Single writers do not imply statistical independence.

| Product | One writer per key and epoch | Consumes → publishes → invalidates |
|---|---|---|
| \(\mathcal E,\mathcal U\) | Acquisition and identity | Wire, declarations and references → immutable observations, population, continuity and authority claims → missing or changed coverage, former membership and superseded editions |
| \(\mathcal M\) | Ordered market owner | Observations and source clocks → cells, flow, lifecycle, releases, path state → stale epochs, withdrawn interest and changed dependencies |
| \(\mathcal S\) | Governing compiler | Corpus, public determinations and reader weights → executable terms, joint relations and provenance → changed readings, supports, programs and scope membership |
| \(\mathcal B\) | Custody | Opening, private facts, exact transition results and mandate → conserved state, reservation rights and reconciliation → spent, stale or unsafe authority |
| Public realization of \(Z^*\), \(K\) | Intelligence owner | Public coordinates, observable interventions, readings and scored outcomes → shared state, forecast laws, uncertainty and withdrawals → all changed predictions and discovered couplings |
| \(\Gamma,\mathcal F\) | Exact kernel | Authenticated facts, terms and actions → admitted support, feasible transitions, bounds and verdicts → conclusions losing their premises. Kernel defines the transition. The named state owner alone commits it. |
| \(\mathcal A,\Pi\) | Joint optimizer, then policy compiler at its distinct boundary | All effective inputs → action graph, incumbent and proof, then compiled executable regions → dependent rows, certificates and guards |
| \(\mathcal D\) | Producer of each derived value | Read trace → atomic forward support and reverse incidences → old and new dependent closure |
| \(\mathcal H\) | Permanent recorder | Immutable events, decisions and results → sealed causal history and evidence indexes → superseded storage locations only |

Authority over facts remains with the issuing party. Authority here means exclusive transition of the desk's corresponding state. Immutable observations, accepted transition records, issuance and past decisions never mutate. Authoritative current roots advance by the writer protocol. Derived read indexes, models, optimizer witnesses and policy images are version-bound and reproducible. Ephemeral scratch space, caches, thread locations and connections carry no unique economic fact. Any queue position, random draw or in-flight byte that can change an outcome is persistent state or a recorded input. A standby may materialize the identical root without write or spend authority.

## III. Publication, causality and invalidation

### III.1 Shared types

The following is the sole logical interface. Field names within a product are unique, in declaration order. `Nat` is a nonnegative integer with no wrap. `Digest` is SHA-256 over domain-separated canonical bytes. `Id<T>` is a typed permanent name allocated by its owner from an epoch and unique native or generated key. `Time<C>` is an exact instant on clock C. Intervals are half-open in effective time unless a term explicitly states endpoint inclusion. Error bounds are closed. A full key includes namespace and incarnation. A dense local handle carries arena, slot and generation and resolves to one full identity. Reject mismatched generation, schema, identity or digest before dereference.

~~~text
Owner       = (domain, shard:Key<Scope>, epoch:Nat)
Version     = (owner:Owner, revision:Nat, root:Digest)
SourceVersion = (source:Key<Source>, stream:Key<Channel>, epoch:Nat,
                 native_position:Ref<OrderCoordinate>, revision:Nat)
Clock       = (clock_id, boot, calibration_epoch, mono_origin, wall_origin,
               offset_bounds, drift_bounds, valid_through)
Observation = (id, source_version:SourceVersion, content_digest:Digest,
               source_time:ReportedTime, receipt_mono, receipt_wall,
               available_at, clock_uncertainty:Ref<Clock>, valid_interval,
               origin, occurrence, correction_parents, bytes:Ref<Bytes>)
Frontier    = (stream, epoch, order_rule, covered_ranges, holes,
               affected_predicate, membership_witness, path_root, clock)
Coverage    = Map<StreamEpoch,Frontier>
Watch       = Point(key) | Absence(key) | Range(index,lo,hi)
            | Members(predicate,domain) | Path(stream,interval,statistic)
            | Resource(key) | Boundary(expression) | Authority(key)
Read        = (watch:Watch, projection, version:Version, reply_root,
               proof_of_coverage, fence_generation)
ReadSet     = (positive_reads, absence_and_membership_reads, path_state,
               source_frontiers:Coverage, clock_bounds, next_boundary,
               authority, causal_parents:Set<Version>, support_root)
Edit<K,V>   = Insert(K,V) | Replace(K,prior_digest,V)
            | Withdraw(K,prior_digest,cause)
Commit      = (id, participants:Map<Owner,(base:Version,next:Version)>,
               causes, decision_record)
Publication<K,V> =
  (owner, epoch, revision, parent, changed_keys, withdrawals,
   causal_parents, coverage, valid_interval, content_root, schema, code,
   commit:Ref<Commit>, edits:Seq<Edit<K,V>>, edges, fences, cursor)
Cursor      = (topic, predicate_digest, schema, owner, version, next_sequence)
Root<V>     = (schema, code, version, state:Ref<V>, coverage, dependencies,
               authority, commit, cursor)
Fence       = (scope:Watch, epoch, generation, cause, effective_from,
               maximum_reach, replacement_condition)
Failure     = Gap(expected,observed,reach) | Fenced(cause,reach)
            | Conflict(base,current) | Invalid(proof_or_schema)
            | Unavailable(external_evidence,affected) | LostAuthority(epoch)
            | Exhausted(resource,reach)
Result<T>   = Ok(T) | Err(Failure)
~~~

A clock, position or value that a source does not supply is typed as `AbsentByProtocol(proof)`. Preserve genuine uncertainty by bounded sets or full admissible support. Never encode absence as numerical zero. Operational failures are commands to fence, repair and disclose affected coverage. They cannot become economic answers.

Encode boundary data by canonical typed products, explicit variant tags, count-prefixed sequences, unique sorted map keys and length-delimited fields. Use shortest unsigned big-endian magnitudes with one zero byte, a sign octet (0 nonnegative, 1 negative) preceding the magnitude for signed values and fixed field arity from the schema. For byte-level interchange use unsigned 64-bit big-endian lengths and counts per frame, chaining content chunks by ordered references for larger objects. Booleans are one octet 0 or 1. Use the declared variant index starting at zero, encoded as an unsigned 64-bit big-endian tag. Prefix variable-width scalar bytes by their byte count. Optional fields require explicit variants. Text is length-delimited UTF-8 preserving verbatim bytes through a separate source reference. Hash the framed type name, schema digest and encoded value. Reject duplicate keys, malformed, overlong, trailing or noncanonical representations. Index by digest and validate underlying identity and content on collision. Shared memory uses prevalidated native layouts with immutable typed references and published layout identity. Physical network encodings remain those of each source. Canonical serialization never runs in the exercise loop.

**Commit representation.** Hash the immutable map contents independently of the descriptor referencing them. The reference graph must be acyclic. A `Version.root` commits to the schema, code, prior revision identity, immutable data tree, dependency and coverage roots. A commit identifies these version tuples and the causal update, excluding the commit reference itself. A cursor references the committed version. References inside an indivisible group use local typed keys resolved in the group's manifest. Cyclic semantic relations are data edges. They are never recursive hashes. Cache canonical ordered subtrees and update only affected paths. For independently reconstructed equality normalize extensional maps by canonical key paths and exclude tree allocation, ingestion order of commuting edits and memory addresses. Preserve historical publication lineage separately from extensional value equality.

### III.2 Order and knowledge

A native position obeys the issuer's order, snapshot base, reset, gap, tie and amendment rules. For a channel with no sequence, preserve channel order, session boundaries, provenance and the precise completeness predicate attested by its protocol. An internally assigned sequence proves only local receipt. Use separate coordinates for acquisition identity, issuer revision and owner revision. Identical retransmission is idempotent under the issuer's occurrence rules. Different content under one immutable identity fences all possible effects until resolved. Preserve genuine repetitions even at identical prices or times.

Form the least happens-before relation containing source precedence, read-from edges, explicit causal references, complete transaction groups, resource serialization, local order where significant and enforced time boundaries. An earlier effective date does not confer earlier knowledge. Record first availability of the evidence, first verified usable derivative and each consumer's actual read. Corrections apply prospectively to knowledge with their declared retroactive economic effect. Recompute affected paths, statistics, remedies and cash adjustments. Never rewrite the forecast or decision made with the old information.

Map monotonic readings into synchronized wall intervals using multiple time authorities, measured offsets, drift and transport uncertainty. Preserve clock boot and calibration identity. Disjoint bounds prove temporal order. Overlapping bounds leave all compatible orders in support unless protocol evidence orders them. A deadline is usable only while the latest possible relevant time precedes its earliest possible expiry, including required transport slack. Alarm at the earliest possible guard change. On drift, reboot or source disagreement widen immediately and rederive monotonic deadlines. Use logical commit order to replay decisions without inventing physical ordering.

A coherent read is a down-set of causes, closed under commit groups, with one consistent version per shared dependency, required path coverage, complete queried populations and a nonempty common validity domain at the intended use. Acquire immutable roots, close over parents, validate all read and fence stamps together, and register reverse support before releasing the read. Registration and validation compete atomically with changes to the watched predicates. If an event wins first, rebind the affected read. If registration wins, the event reaches the new dependent. Independent writers commute only when both orders preserve all queries, future transitions and emitted effects. Resolve noncommuting races at the owning authority and record the choice. Never sort away transient triggers.

### III.3 Operations on the owned representation

~~~text
attach(topic, predicate, schema, authority) -> Result<Root<Projection>>
subscribe(cursor) -> Result<OrderedStream<Publication>>
validate(read_set, use_interval, operation) -> Result<ValidityWitness>
prepare(base_versions, reads, proposed_edits, edges, fences) -> Result<Prepared>
commit(prepared, authority_epoch) -> Result<Commit>
repair(cursor, affected, required_paths) -> Result<(Root<Projection>,PathProof)>
transfer(old_epoch, new_epoch, root, final_cursor, liabilities) -> Result<Commit>
~~~

These are logical operations on §1 pages, watch indexes and §8 roots. Attach by acquiring the root and next exclusive cursor as one value. A watch registers once. Publication transfers a changed handle or an ordered crossing. Validate a use against its own guards. Repair by a pinned successor interval or a newer coherent root containing all required path state. Only dependent authority is fenced on a gap. Reclaim unreachable generations after their readers release them and their durable successors are established.

### III.4 Exact incremental algebra

For each result store a pure successor function, sufficient state, observed support, open admission predicates, validity region and outgoing incidence. Maintain indexes both ways for equality, range, intervals, membership, source, authority, resource, absence, anti-join, temporal and latent exposure. A query's domain is itself a read. Register possible discovery predicates even with zero matches.

Represent relation deltas by signed multiplicities on stable identities. Replacement retracts old and adds new atomically. For products use
\(\Delta(RS)=\Delta R\,S+R\,\Delta S+\Delta R\,\Delta S\)
on old inputs. Maintain multiplicities for distinct and zero crossings for absence. For minima, ranks and nonlinear aggregates retain indexed alternatives and exact supporting statistics. On deletion expose the next witness. Preserve event order for noncommutative operations. A noninvertible filter requires retained versioned sufficient subcomputations and recomputation of the affected suffix, including corrections. A true all-history effect is handled by the responsible owner with immediate invalidation and parallel replacement.

Let \(C_0\) include changed keys, fired predicate watches and crossed clock boundaries. Iterate
\(C_{i+1}=C_i\cup\operatorname{dependents}_{old\cup new}(C_i)\)
along potentially changed effects. Stop propagation at a proved unchanged output **and** unchanged future behavior or at a validated region covering the change. Rebind support even when the value is equal. For cycles maintain strongly connected components. Compute monotone closure by signed retraction and least fixed point from grounded supports. For nonmonotone cycles solve the simultaneous relation and retain all admissible solutions with evidence. Self-supporting conclusions are inadmissible. Commit result, edges and next clock together.

Maintain exact next crossings for release windows, samples, deadlines, tiers, rates, inventory decay, validity, halts, margin, expiry and recovery. Between boundaries carry functions of time with certified envelopes. Split at all changes of enabled action. An unresolved crossing fences at its earliest possible instant. Time advances independently of receipts.

**Local progress theorem.** For any read or exercise, close its support under causes, potential effects of gaps, absence and membership, shared resources, paths and time. Two worlds agreeing on that closure and its completeness yield identical enabled transitions, values and successor support by the sufficient-state equations and induction over the dependency components. Each external transition commutes with this projection until it touches a registered predicate, at which point invalidation precedes use. Thus waiting for unrelated history cannot improve the answer. Omitting an indispensable dependency violates the hypothesis. A genuinely global change must propagate globally. Neither a scalar head nor a fixed staleness allowance proves independence.

## IV. Physical operating architecture

### IV.1 Execution domains and data contracts

Each interface below uses §III for roots, revisions, repair, failure and withdrawal. All references include their schema. Every change independently signals affected strategic subscriptions and compiled guards. The recorder receives immutable references to both the change and its effects.

~~~text
Universe = (entities, aliases_with_proofs, reference_graph, population_predicates,
            membership, closures, entitlements, editions, coverage)
Cell = (slot, incarnation, origin_capacity, instrument, listing, protocol, epoch,
        sequence, raw_identity, dimensions, levels, status, continuity, clock)
Market = (cells, top_views, releases, determinations, path_statistics,
          ordered_events, transient_crossings, membership)
Factor = (scope, grounded_coordinates, relation, program, force, basis_order,
          completion, authority, passages, effective_times, reads, trial_refs)
Meaning = (factor_map, claim_incidence, joint_support, public_constraints,
           open_partitions, semantic_law_inputs, trials, census, provenance)
Factors(selector) -> Result<Root<Meaning>>
FactorsSince(cursor,selector) -> Result<OrderedStream<Publication<FactorKey,Factor>>>
WorldState = (exact_public_root, ordered_filters, set_state, address_index,
              dynamic_graph, model_version, novelty, outcome_history)
Law = (scope, intervention_domain, causal_kernel, latent_variables, joint_support,
       conditioning, uncertainty_set, calibration, coverage, reads, expiry)
Forecast = (claim, policy_condition, horizon, model, training_reads, issuance_reads,
            issuance_clock, target_definition, distribution, calibration_version)
Model = (architecture, weights, arithmetic, optimizer_state, seeds, training_frontier,
         features, normalization, calibration, validation, update_order)
Discovery = (generator, domain, index_root, members, admissibility, remaining_bound)
~~~

`FactorsSince` includes scoped removals, replacements and the changed auxiliary roots of `Meaning` in its commit. Bind the selector to both the current matching set and future members. A cut integer alone cannot identify a semantic snapshot. A newly attached reader obtains the complete relation before applying its exact successor stream. No request to the catalog is permitted at exercise.

Place ordered acquisition, market publication, custody and reaction on independent reserved cores with partitioned memory, interrupt affinity and independent queues. Separate semantic inference, prediction serving, numerical search, certification, training and archival by reserved CPU, memory bandwidth, storage queues and accelerator scheduling. Reserve capacity for invalidation, emergency cancellation, outcomes and failover before allocating speculative work. Bind memory to its writer's locality. Immutable versioned shared pages feed local readers. Remote consumers receive ordered projections with explicit coverage. No shared global lock, allocator, executor queue or disk flush may couple these domains.

### IV.2 Acquisition and markets

Discover every reachable active, scheduled, closed and settled product and every observable source, including non-executable venues, primary authorities, clocks, clearing, financing and rails. Maintain open recursive enumeration by publisher-defined pagination, snapshot identity, change subscriptions, amendment feeds, bidirectional references and completion witnesses. Overlap subscription with enumeration and reconcile the intervening suffix. For mutable pagination require a coherent snapshot or checked reconciliation proving completeness. Immediate push or continuous acquisition at the source's physical publication limit is mandatory. A missing permission or unavailable source is explicit and local. Track acquisition until closure. Preserve nullable replies, errors, throttle signals and evolving schemas exactly. Unknown schemas trigger acquisition and a fence on possible effect.

An ordered handler owns each indivisible feed sequence. Decode once into dimensioned ticks, lots and values with proved exact fixed-width fast ranges and lossless wider representations. Partition by actual order dependencies. Preserve sequence through parallel decode and bind each event's complete operation group to one publication. Maintain fixed slot generations, path-copy price indexes, full depth distinct from top, origin versus mirror capacity, queue and self interest, prints, auctions, RFQs, negotiated interest, lifecycle, releases, benchmark windows, corporate actions, determinations and finality. Independent streams never refresh each other. A calm book remains current only under its own epoch's proven liveness and unchanged validity. Detect halt, disconnect, correction, retirement, reset and gap before reuse. Reconnect by coherent replacement, retaining explicit path requirements.

A declaration incurs normalization once per new semantic content and binding. An identical restatement still advances evidence, identity, provenance, dependency membership, parent pins, coverage and time as required. Reuse interpreted content only after checking authority, applicability, inherited terms, reopen status and all changed reference edges. Repeated enumeration cannot reinsert economic capacity.

### IV.3 Governing meaning and discovery

Maintain the least transitive closure of definitions, imported authorities, filings, methodologies, tables, schedules, laws, notices and ordered amendments in every language and medium. Capture mutable content immutably with timestamp, issuer, digest and exact verbatim or spatial/temporal spans. Index hierarchical manifests by lossless unions. Route by reference, coordinate and scope with certified subtree exclusions. Compile changed clauses locally with owned hardware-accelerated span, structure and equivariant partition heads in one bounded forward pass per clause or question. Parallelize independent spans. Bind a question to the complete relevant manifest and conditions. No generation, batch delay, retry decoding, fixed context truncation, phrase table or product branch. Size and schedule by actual content and output.

Construct one grounded credal hypergraph. Vertices are equivalence classes of evidenced spans with units and clocks. Edges carry typed operators, premises, evidence, force, stratum, interval and calibrated alternatives. Unification requires a proof or remains a coupled hypothesis. Preserve separation of quantity, report and empowered determination. Build compositional operations for quantities, comparators, dates, periods, parties, conditions, populations, quantifiers, arithmetic, timing, calendars, path statistics, inheritance, exceptions, fallback, discretion, review, void, undefined and graded schedules. Preserve precedence by issuer authority and effective lineage. Reordering the same corpus under an identical reader yields identical meaning. Update knowledge time independently.

Facts accumulate idempotently. Distinguish factual inconsistency, normative silence, normative clash and discretionary completion. Represent supporting and opposing normative evidence by a pair of bits with separate support traces. Apply an established override only on its licensed region. Preserve sequential partiality, including operand order and undefined branches. Keep all concrete completion values when a later query can distinguish them. A partial truth abstraction may collapse undefined-containing sets only under a proved observation congruence. Each assertion flows upward through factual record, corpus declaration, definitional equality, normative consequence and query hypothesis. A query assumption has lexical scope. Derived conclusions carry the weakest applicable force of their premises. A report establishes its issuance. Constitutive force requires the appropriate issuer acting within power.

Use positive, mutually exclusive and exhaustive answer partitions. For \(k\) binary predicates let \(B\) be all jointly admissible truth cells before a proposed restriction. The possible inhabited supports are \(\mathcal P(B)\setminus\{\emptyset\}\), further restricted only by established premises. Two unrestricted predicates have four cells and **15** inhabited subsets. Seven requires three eligible cells or another proved reduction. Represent large partitions by shared symbolic predicates and weighted decision circuits. Normalize the entire distribution over mutually consistent alternatives. Preserve genuine openness, trained abstention and dependencies of arbitrary arity. Score unordered alternatives equivariantly in one pass. Orthogonal questions factor only with justified recomposition.

Lower the shared relation to exact cash programs retaining every governing basis. Use declarations and established clearing restrictions immediately on their own force. An inferred exclusion enters \(K\) with calibrated failure mass and an explicit losing completion. It cannot shrink \(\Gamma\). A syntactically complete reading alone cannot establish a hard exclusion. Validate every reader and repeat determinism across the full reachable population including unseen products. Reproduce every deterministic recorded settlement, boundary, revision and fallback. Admit a discrepancy only on independent evidence of an allowed discretionary or erroneous determination, otherwise block reader promotion. Measure empirical failure by wall kind and version before assigning evidentiary weight.

### IV.4 Predictive intelligence and discovery

Maintain one owned, foundation-initialized representation with a structural exact projection, recurrent ordered filters, invariant set aggregation, typed relational incidence and an addressable evidence memory. A read forks state and agrees with the same query in isolation. Preserve missing value and missing time separately. Preserve exact coordinates under changes of model and bank membership. Use deterministic reduction order independent of presentation and batch neighbors. Public observations, observable desk interventions, their consequences and structural witnesses inform prediction. Private balances, authorization and noncausal accounting cannot enter world, settlement or execution prediction through features, normalization, training labels, keys, attention masks or selection metadata. A separate funded read combines predictions with private constraints. Counterexamples enter supervision through their public structural consequences.

Register bidirectional standing queries for every observation, claim and potential relation. Maintain inverted indexes, interval and unit transforms, reference reachability, open join predicates and hierarchical blocks of unexpanded combinations. Cover the whole relational product by a disjoint symbolic search partition. A block can remain implicit only with exact representation, a sound bound on every descendant's possible impact and a trigger reopening it. Unknown impact has unbounded priority potential and remains in separation. A learned retrieval score schedules work and cannot prove absence. New metadata or a novel observation can create a previously unnamed relation and invalidate a previously empty query. Price a new claim before any trade in it from meaning, settlement laws and related evidence. Preserve uncertainty for unidentified effects.

Issue a joint intervention-conditioned law over paths from next tick through release and continuation. Include sources and their revisions, prices, determination, hidden and replenishing liquidity, queue, latency, flow, counterparty choice, selection, leakage, depth, own impact, adverse partials, fill/payout dependence, future opportunities and capital recovery. Measure \(\operatorname{Cov}(\phi,Y)\) jointly with fill fraction \(\phi\) and payout \(Y\). Separate physical laws from pricing measures. A market price can constrain a pricing measure only with its trading hypotheses. A bridge to physical probabilities requires its own evidence. Distinguish observed RFQ state from latent execution price and size. Initially cover adverse contact uncertainty explicitly and start from trajectories, rules, determinations and exact refutations. Never assume a touch fill or require prior fills to begin.

Maintain competing nonconvex law families, latent marginals, normalization, joint supports and conditioning evidence. For normalized finite factors use exact sum-product over compatible cliques with running intersection, complete separators and nonzero partition function. Treat interval and coupled-law extrema by joint optimization. Preserve dependence under every downstream projection. With prior TV radius \(d\) and anchor event mass at least \(m>d\), condition anchors and transport a radius at most \(\min(1,d/m)\). Otherwise establish conditioning for every law directly or widen to the entire admissible posterior family. Preserve hard paths. Detect structural novelty by explicit support and calibration-domain membership. Widen immediately on novelty, selection shift, lost coverage or drift. Tighten only with evidenced coverage.

**Publication of actual changes.** A law publication supplies the conditional kernel, proof domain and an indexed map from input predicates to signed replacements of affected sufficient statistics. For an event with old likelihood \(\ell\) and revised likelihood \(\ell'\), retract the original factor and insert the new one at its causal location, then recompute affected normalizers and successor messages. Never divide by a possibly zero prior likelihood. Preserve dated path order by composing transition summaries only with an associative, query-preserving composition proof. An unchanged public marginal cannot justify skipping a change to joint dependence. An intervention comparison binds the same environment identity to both intervention kernels, with support, outcome law and elapsed time conditional on each act. This includes the effects of information acquired by trading.

### IV.5 Learning and prospective validation

Persist a forecast with its law before use. Require training causes contained in issuance knowledge, issuance strictly before first usable determination, close and settlement, with uncertainty bounds proving the inequalities. Record intervening actions and censorship. Score the immutable prediction against its specified target before any learning from that outcome. Keep corrections paired with original issuance and revise sufficient statistics exactly. Counterexamples train distinction and repair. They are not observations of frequency.

Use one joint online update of encoder and all heads, with versioned gradients, normalization, optimizer, seeds and deterministic reduction. Ingest every trajectory, intervention, fill, refusal, slippage, settlement, revelation, amendment and counterexample through indexed sufficient state. Publish the effects of new evidence immediately, including withdrawal of an unsupported law. Training computes replacements independently. A prior model may serve a new event only through its certified update or widened validity domain. Record training coverage and outstanding effects. Promote new weights atomically with all changed readings, laws and downstream invalidations after their evidence and determinism checks. Reprice immediately. No detached trainers, permanently frozen encoder or external live model service.

Track prequential Brier and log scores, net log growth, calibration and selective exposure by horizon, regime, listing novelty, source, class, venue and capital scale. For every proposed statistical restriction register the target, common filtration, predictable selection/stake, null, conditioning, test budget and simultaneous coverage proof. Use nonnegative test supermartingales with initial value one and threshold \(1/\alpha\). Allocate joint error by a declared mixture or simultaneous bound. For a likelihood-ratio process with proved regret \(R_n\) use
\(D_{\rm KL}(\hat p_n\Vert p)\le(\log(1/\alpha)+R_n)/n\)
on its survival event. Use exact outward bounds including Pinsker \({\rm TV}\le\sqrt{D_{\rm KL}/2}\). Preserve mass on unseen losses. Apply these formulas only under their sampling and conditional hypotheses. Untried actions acquire no fictional outcomes. Overlapping test tickets escrow evidence stake, refund or settle once and update aggregate alarms after the coupled observation. Test wealth cannot fund trading. A finite feature test alone cannot certify full path coverage.

Require anytime-valid superiority against same-knowledge contemporaneous market forecasts and the exact-only policy over all specified populations (§XII). Use predictable paired comparisons, measured costs, action overlap and an explicit identification proof for any counterfactual claim. Keep unidentifiable effects bounded. Shadow outcomes remain separate from realized results.

## V. Joint portfolio and continuation

### V.1 The maintained problem

~~~text
Capacity = (origin, epoch, native_resource, unit, remaining, conversions, self_claims)
Resource = (keeper, pool, asset, availability_interval, lot_or_limit, eligibility)
Effect = (cause, term, guard, signed_postings, resource_changes, successor)
Act = (key, scope, rights, predicates, controls, quantities, route, priority,
       capacity_uses, effect_program, observations, obligations, residual_actions)
Episode = (information_partition, reachable_prefixes, actions, kernels,
           duration, release_schedule, successor, continuation)
Row = (id, domain, coefficients, sense, bound, support, validity_region)
Problem = (reads, act_generators, incidence, components, joint_laws, resources,
           episodes, rows, columns, primal, dual, basis, cuts, open_regions,
           incumbent, bounds, continuation, next_crossings)
Proof = (statement, domain, assumptions, witnesses, checker_version, reads)
Candidate = (policy, inherited_state, post_grid_plan, reachability, coverage,
             rate_bounds, paired_bounds, optimality_bounds, exact_proofs,
             release_schedule, execution_priority, residual_frontier)
Verdict<T> = Established(T,Proof) | Refuted(kind,witness,violation) | Rejected(reason)
~~~

Enumerate admissible transitions from rights, protocols, observations and resources. Preserve a generator for every reachable transition family even before a feasible column appears. The decision space includes hold, all sizes and sides, takes, resting two-sided quotes, amendments, cancellations, skew, slicing, probes, hedging, early exit, replications, packages, passive acquisition and resale, conversions, exercise and delivery, auctions, negotiations, RFQs, inventory internalization, borrowing, financing, transfers, yield, source acquisition, inquiries, model updates and further computation. Compose by sequencing, concurrent product with shared resource constraints, conditional choice and recurrence. A new right enters this algebra through declared triggers, parameters and effects.

For each common information history \(h\), use one decision variable \(x_h\) over the enabled controls. In finite perfect-recall sequence form use nonnegative realization weights with unit root and child sum equal to parent realization at each information set. Tie identical information sets across laws. Branch probabilities belong to the environment. Preserve complete histories or a proven sufficient statistic for persistent hidden states. Account for partial knowledge, asynchronous and simultaneous crossings, whipsaws, repeated activation, unobserved queue changes and correlations revealed by fills. For continuing policies certify invariant regions and continuation bounds on the residual histories. A finite tree must carry its entire boundary successor.

A native capacity \(j\) has one bound \(b_j(h)\). For every reachable prefix aggregate native-equivalent consumption \(\sum_a C_{ja}(h)x_a(h)\le b_j(h)\) on the actual exercised quantities. For random policies enforce on every possible realization. Apply the same incidence to alternative routes, replicas, mirrored levels, synthetic packages and incompatible contingent rights. Self-trade and crossed use of one's own liquidity are forbidden. Preserve independent levels and genuine replenishment by new evidenced occurrence. Jointly account for positions, working orders, unexposed books and every reachable new issue. A continuous relaxation can supply an upper bound. Admission uses actual native ticks, lots and quantities.

**Coverage interface.** A generator denotes a relation, including actions with no current enumerated column. Every pricing operation carries an exact partition proof for the domain it represents.

~~~text
RegionId      = (generator_id, parameter_predicate, support_revision)
Partition     = (parent_region, disjoint_children, union_proof, lifting_map)
Separation    = Improving(column,witness) | Violating(row,witness)
              | Covered(region,bound,proof) | Partitioned(partition,child_bounds)
SearchState   = (problem_root, checked_candidates, ordered_open_regions,
                 exclusions, continuation_bounds, work_cursor, elapsed_budget)
SearchEvent   = Change(publication) | Crossing(clock_witness)
              | Counterexample(verdict) | Resume(cursor) | Interrupt(boundary)
SearchOutput  = (state:SearchState, publications:Seq<Candidate>,
                 retractions:Set<PolicyId>, causes, remaining_gap)
~~~

A retraction from search invalidates the named proof only on a proved premise failure. It cannot spend, release or revoke by search status. Initialize an uncovered maximization region with \(+\infty\) and an unproved candidate lower value with \(-\infty\). Maintain one covering family for all open, proved and realized regions. An iteration either emits a witness, proves a region bound or partitions without loss. Persist the exact cursor after each atomic advance. Schedule periodic refinement of every unresolved material region, interrupt even under continuous message arrival, drain committed candidate reports and apply all intervening invalidations before selection. Convergence to a stated tolerance requires exhaustive fair separation, closed valid outer bounds and attainable inner policies converging on the specified domain. A deadline supplies none of these hypotheses.

### V.2 Incremental solution algorithm

Apply §6 to the maintained state and §7 to each candidate that qualifies.

### V.3 Exact certification contract

All optimization claims use one kernel and the same reconstructed policy. Generate rational proposals from numerical search with exact outward error enclosures. Verify coefficient derivation from source-bound primitives, world coverage, law coverage, all omitted alternatives, scale, dimensions, chronology and actual fill plans. A signed position fixes its instrument exposure, while the submitted gross fills fix true cost. A minimizing book cost is valid for an executable plan only when attained by the plan. Model opposing maker contingencies by their reachable executions. Never hide fees in netted quantities.

| Reduction | Checked premises and conclusion |
|---|---|
| LP, lattice and support | For the minimization above check primal, \(A^\top y\le c\), gap \(c^\top x-b^\top y\). Farkas uses \(A^\top y\ge0,b^\top y<0\). An improving ray needs feasible origin, \(d\ge0,Ad=0,c^\top d<0\). A feasible lattice point is optimal with valid gap strictly below the objective quantum. Check mass, shared marginals, bond and nonempty global extension before pricing. |
| Payoff support | For every admitted path include ordered bases, interval alternatives and coupled joint choices. A hull plus recession representation requires a coverage proof. Check signs on all generators and rays, actual knot values, both limits, open endpoints and tails on the full declared domain, including negative underlyings. For arbitrary continuous or path functions use certified range and tail proofs on an exhaustive partition. Distinguish an unattained infimum from a realized counterexample. |
| Structured settlements | Apply a cardinality bound only on authoritative population and tie rules. On \(0\le y\le1,\sum y_i\le k,q_i\ge0\), worst liability is \(\min_{t\ge0}kt+\sum_i[q_i-t]_+\). This mathematical rank constraint supplies no discovery cutoff. For genuinely multi-affine independent box coordinates use vertex coverage. Repeated literals and coupled coordinates require continuous separation. Preserve fractional, fair-price, exceptional and finally rounded programs, including strict bin edges. |
| Arbitrary packages | Prove \(R(\omega)+\sum_i y_iP_i(\omega)-\sum_j x_jH_j(\omega)\ge R_{\rm committed}(\omega)\) over every compatible completion after each action. Jointly optimize parent acquisition, overlapping liabilities, RFQs and residual resale. Preserve all co-factors in strengthened cuts. A chain \(u_i\le t\le v_j\) in the unit cube implies \(\prod u_i\prod(1-v_j)\le r^rs^s/(r+s)^{r+s}\) for positive counts \(r,s\). Repeated interactions beyond the proof stay in the separator. |
| Execution and recourse | For affine fills the per-level reduced value includes \(d\sigma(\mathbb E\phi(\mathbb EY-p)+\operatorname{Cov}(\phi,Y))-\lambda^\top m\) with depth \(d\), sign \(\sigma\), price \(p\), consumption \(m\) and all costs. It is a marginal under the linear model. Full sizing uses joint log wealth including no fill, toxic flow, maker rebates, replenishment, information leakage and adverse successors. |
| Sequential priority | Under fixed independent success and separable unwind cost, sort ascending \(p_i u_i/(1-p_i)\) by exact cross-products, putting certain positive-cost legs last, neutral zero-cost certain legs in a fixed equivalence class. With dependence or decay evaluate complete causal recourse, including simultaneous, delayed and protective actions. Publish the exact transitive order of feasible schedules by certified continuation value, with canonical ties. |
| Funding dynamics | Use recognized liability supports only with keeper evidence, including exclusivity, directional ladders and originating-event eligibility. Check prefill peak funding before postfill relief. Optimize release-confirmed tranches against finite remaining depth. A capacity fixed point needs its concavity, eligibility and attainability hypotheses. A physical transfer competes with synthetic release under the same resource-time constraints. |
| Risk and stopping | Transport option or pricing bounds to physical risk only with certified joint measure constraints. Use adapted exercise on the actual filtration. Derive queue stopping thresholds only with verified transition, priority, capacity and monotonicity assumptions. A discrete transition bound supplies no wall-clock exclusion. |

For a positive rational multiplier \(x\) use \(z=(x-1)/(x+1)\) and the enclosure
\[
\log x\in 2\sum_{j=0}^{n-1}\frac{z^{2j+1}}{2j+1}
\ \pm\ \frac{2|z|^{2n+1}}{1-z^2}.
\]
Range-reduce exactly and refine until the comparison separates or equality is proved. Propagate sign reversals and all errors. Numerical precision cannot cap economic discovery.

For candidate growth use exact lower log endpoints and a checked minimization dual on a domain covering every admissible law, including real probabilities and auxiliary projections. For the global upper bound use \(\log X\le\log R+(X-R)/R,\ R>0\), a certified mixture of whole adverse laws and a checked upper support over every feasible portfolio. The mixture supplies a bound even if it lies outside a nonconvex family. It cannot replace that family. Use inverse-wealth saddle equality only for an established positive compact convex attainable set and appropriate compact convex laws. Retain unseen catastrophic states in reverse-KL bounds. For paired comparison bound the difference under the same law with aligned trajectories, branch likelihoods and continuation. Check dynamic upper and lower extensions under §I.3. A favorable finite projection requires full residual and reachability proofs.

## VI. Exact authority and one conserved bankroll

### VI.1 Kernel and claim identity

The pure, zero-dependency `#![no_std]` exact kernel defines canonical state transitions, payoff, cash, margin, financing, fee, growth, information value, bounds, risk, conservation and authorization. Every state-bearing operation is extracted and refined in Lean 4. `view` indexes decoded evidence and applies the canonical transitions. Codecs prove byte fidelity. Learned and numerical engines propose inputs. The single kernel proves consequences. No imperative validity checker, parallel reserve formula or floating-point authority may substitute.

~~~text
Subject = (proposition, policy_or_event, reads, support, terms, clock, byte_binding)
verify(subject, proof_inputs) -> Verdict<Consequence>
transition(state_root, event, established_consequence) -> Verdict<Successor>
Custody = (era, openings, statements, posting_log, balances, lots, working,
           escrow, margin, eligibility, migration_rights, losses, obligations,
           grants, exercises, reservations, tombstones, conflicts, authority)
Reservation = (id, owner_epoch, resource_set, capacities, reachable_machine,
               reserve_function, inherited, unspent, consumed, discharge_proof)
WireBinding = (protocol_revision, authenticated_session, template, typed_fields,
               payload_identity, rounding, terms, permissible_dynamic_fields)
~~~

Verify each distinct claim once under exactly its premises. Portfolio certification and custody admission concern distinct propositions. Custody independently derives the current cumulative transition from the exact outgoing economic bytes using the same kernel. Bind proofs to role, route, epoch, lot, membership, model, terms, authority, versions, guard, successor and arithmetic range. `Refuted` supplies a checked admissible violation. `Rejected` identifies malformed input, missing premise, wrong system, unsupported proof or exhausted arithmetic representation and triggers repair. A timeout leaves the proof incomplete. Neither establishes economic inferiority. Route every counterexample to the affected separator, interpretation and learning records.

Tier 1 requires strictly positive worst net surplus over all applicable constitutive paths after costs. For an order that may never fill, report any conditional completed-fill floor explicitly with its conditioning and a separate unconditional bound. A zero-gain no-fill path prevents a strictly positive unconditional floor. Tier 2 requires calibrated common-law growth evidence, authorized downside and the same hard pathwise safety. Bind downside per world to at least \([-\mathrm{payoff}_w]_+\), include actual costs and maintain genuine conditioning coverage for KR and GROW claims. No learned exclusion changes hard admission. Each tier can operate while the other has no profitable opportunity.

### VI.2 Inception and term-derived accounting

Before the first order on an account take the keeper-attested opening at trading inception on the permanent era. Record all balances at every stated scope, positions, holds and existing working orders. Link inherited orders to later lifecycle and posting identities. Pre-inception history is unnecessary. For every keeper coordinate \(k\),

\[
B_k(t)=B_k(t_0)+\sum_{t_0<u\le t}\operatorname{eval}(\mathrm{term}_u,\mathrm{occurrence}_u,k).
\]

Keep the statement stream independent of this calculation. Bind a term identity to one expression, dimensions, arity, scales, validity and source. One occurrence supplies one consistent vector across pools on each realized path. Apply the actual scope's aggregation, rounding, fee and posting order. Include corrections, busts, commissions, borrowing, interest, rewards, rebates, gas, cash legs, exercise, assignment, forks, financing, variation margin, delivery and settlement. Preserve order accumulators, tier state and residuals through partials. Reconcile each comparable native statement against its exact covered prefix. A delayed posting retains its liability. A gap in keeper coverage, conflict, funding deficit or any nonzero unexplained residual fences risk increase on the account immediately. Restore only on complete attested coverage and exact zero residual. Never overwrite a discrepancy with a new opening.

Every lot has immutable origin and remaining basis. Partition by exact quantity and additive basis, tracking prior net receipts and residual liability independently of lot splits. Concurrent passive exit and RFQ cover require disjoint rights or an exact joint coverage proof respecting all conduct prohibitions. A sale covered at maturity can consume immediate buying power. Marking, inventory, spendable cash and encumbrance are separate projections.

For transfers, atomically debit unencumbered principal and fee, put principal into keyed escrow, and credit destination or refund exactly once on final evidence, replacing escrow. Preserve idempotent tombstones, eligibility by origin and matched migration rights. A return of migrated capital consumes its provenance allowance. Loss-driven balance differences cannot authorize a refill. Apply conversion, holds, destination fees and finality. Value positive assets at safe lower FX and liabilities at safe upper FX for a lower enclosure. Exact attainment requires joint rate support. Haircuts credit eligible positive collateral by the established fraction. A reporting conversion cannot fund a segregated shortfall.

### VI.3 Reachable resource machine

Form the synchronized product of all inherited liabilities, candidate actions, exercises, outstanding writes, funds in transit, market moves, keeper choices and clock states by shared causal and resource identity. Represent it by sparse guarded transitions and symbolic invariants. Include simultaneous moves and every feasible sequential order, repeated reversals, arbitrary partial fills, missed exits, auto-cancels, corrections, price improvement, call, liquidation, ADL, delivery and failed hedge. Only protocol-enforced atomicity or proved exclusion removes an interleaving. Probability, favorable correlation and a local intention to cancel supply no exclusion.

For state \(s\), transition \(e:s\to s'\), pool \(p\), signed debit \(d_p(e)\) and nonnegative maintenance \(m_p(s)\), compute or certify a continuation reserve

\[
R_p(s)\ge m_p(s),\qquad R_p(s)\ge d_p(e)+R_p(s')\quad\text{for every reachable }e.
\]

The least reserve is the supremum over finite prefixes of accumulated debit plus final maintenance including the empty prefix. Telescoping proves sufficiency. Every prefix forces the corresponding lower bound. Maintain a checked inductive majorant when exact minimization continues. Independently check keeper pre-admission, state-dependent portfolio margin and noncash restrictions at every transition. A rule that couples pools requires its joint feasible set in addition to component inequalities. Reserve only the increment over already represented encumbrance. Track cumulative realized losses and remaining worst-case joint downside under each actual bound across every account. A stricter bound can only remove authority. No restart, hedge promise or new deposit resets prior losses.

For each origin level, lot, quota, credit line and cash right maintain one owner and one unit-conserving allocation. A reservation owns a set of enabled transitions, including successor rights after exercise. For any reachable prefix total allocation and outstanding use cannot exceed evidenced capacity. Share a unit across mutually exclusive branches only with a verified exclusion enforced by the same atomic consumption transition. If two independent executors can both spend a unit, they require disjoint preallocated rights or one common admission owner. A reservation cancels future rights on revocation. It cannot erase liabilities already created. Release only the proved excess over all remaining obligations after authoritative discharge.

### VI.4 Exact reductions on the admission path

* For joint cash and inventory with independent admissible fill intervals and affine signed incremental returns \(a_i(\omega)\), the worst addition at fixed world is \(\sum_i\min(l_i a_i,h_i a_i)\). Maintain the sum incrementally. Intersect refinements by evidence. Preserve joint reachability when intervals couple. A reducing sale must fit the least attainable available inventory.
* For separable convex fill costs vanishing at zero use the sum of smaller endpoint profits. For nonempty proper subsets of at least two additive legs sum the negative entries, dropping the largest entry if all are negative, or the smallest single entry if none are negative. For a ticket \(f\ge0\) on any positive fraction and full gross return \(r\), the continuous infimum is \(\min(0,r)-f\). For \(N>0\) equal lots the minimum is \(\min(0,\min(r/N,r)-f)\). Preserve discontinuities, limit values and actual lot domains.
* For nonseparable risks compile support functions, sparse factor separators and inductive reserve envelopes in preparation. Exercise evaluates their indexed residual transitions. Universal \(2^M\) fill-subset enumeration, fixed leg counts and unproved independent-corner reductions are forbidden. A conservative bound can authorize a safe policy. Failure of that bound sends the policy to tighter separation and cannot prove it infeasible.
* Bind each principal, fee, incentive and financing expression to actual role, price, size, cumulative volume and native rounding period. Apply a ticket once at its triggering event. Check price-improvement ranges including off-grid intermediate prices. A quadratic binary fee may use limit outlay monotonicity only with its verified rate and price hypotheses. Preserve the exact signed accumulator through fills. Bound wash turnover at gross cost.
* Enforce \(\max(\mathrm{existing},\mathrm{postCancelFloor})+\mathrm{added}\le\mathrm{cash}\) on a coupled cancel-relief pool. Permit authorized reducing cancels at zero headroom. After a deficit allow only proved protective transitions respecting the keeper and deficit-recovery inequalities. Recheck phase two on **confirmed** phase-one release. Unconfirmed proceeds, requested cancellations and pending transfers confer zero additional authority.

## VII. Policy publication and physical execution

### VII.1 Independent generations

~~~text
PolicyId   = (owner_epoch, generation, scope, policy_digest)
ExerciseId = (policy_id, branch, slot, occurrence)
Region     = (predicate, continuous_parameters, validity, crossings,
              coverage, proof, outside_effect)
Branch     = (source_state, observed_guard, controls, wire_bindings, priority,
              exact_checks, effects, residual_state, hedge_and_cancel)
Policy     = (id, predecessor_set, reads, law_versions, regions, branches,
              price_size_skew_functions, reachability, economic_certificate,
              capacity_certificate, reservation_ids, expiry, cancellation_rights)
PreparedPolicy = (request_id, base_versions, alternatives, slots, reservations,
              proofs, templates, transport_rights, commit_scope, deadline)
Intent     = (exercise_id, era, epoch, client_key, reads, reservation_transition,
              exact_payload, byte_digest, session, deadline, prior_state, proof)
Transport  = (intent, attempt, connection_epoch, byte_offset, possible_delivery,
              transmit_evidence, reply_ids, reconciliation)
preparePolicy(candidate, current_resources) -> Result<PreparedPolicy>
activate(prepared:PreparedPolicy, expected_predecessors) -> Result<Root<Policy>>
react(change_or_timer, region, state) -> Verdict<EnabledTransition>
admit(intent_fields, current_rights, payload) -> Verdict<DurableIntentTransition>
emit(committed_intent, live_fences, offset) -> Transport
advance(transport_or_keeper_event, custody_root) -> Verdict<Successor>
~~~

A policy is an immutable, finite description of a possibly recurrent transducer. Its current node, exact counters, consumed occurrences and residual authority are durable state. A branch occurrence is the canonical triggering event or ordered composite plus activation ordinal in the transducer. Duplicate delivery reuses the same identity. Re-entry requires a fresh enabled transition and residual capacity. Evidence read set, policy generation, reservation, exercise occurrence and tape position have distinct equality relations. Multiple improvements can share a read set. One scope can advance while another retains its generation.

**Prepare.** Compile exact parametric guards over the complete admitted region, including companion inputs, extrema, price and size functions, inventory skew, role changes, time and adverse recourse. Split on discontinuities, grid boundaries, activation, override and invalidation surfaces. Prove each branch's control, funding and economic validity everywhere in the region. Prebind terms, protocol bytes, dynamic fields, credentials, deadlines, transport and quota rights. Custody checks all proposed alternatives together, returning their admissible complete bundles, slots and versions. Missing required legs reject that bundle. A changed subset requires a new joint comparison. Tentative preparation cannot strip serving protection.

**Publish.** Use §III commit to install policy, incidence, current node, custody rights and cancellation authority together. Revalidate every required version or certified region transition. Fence fresh predecessor exercise in that same transaction. Transfer all inherited spent slots, possible writes and liabilities. If exercise won first, include its effect and retry preparation on the successor. If activation won, the old exercise fails its epoch check. Expired preparations release only uncommitted rights. Distinct valid generations coexist on disjoint or jointly certified resources.

**React.** Every publisher indexes subscribed guards and affected strategy rows directly. Deliver every economically meaningful crossing in order, including transient excursions between two equal cells. Use coherent companion values at that event, then validate current authority at admission. A price move within the same generation can change exact size, fire, cancel, reprice, hedge or remain armed. A move outside coverage invalidates its dependents and starts immediate strategic replacement. A book-only event must be able to generate an entirely new comparison and policy while custody, catalog and tape positions are constant. A clock-only crossing has the same authority. A qualifying existing guard never waits for that solve.

**Admit.** Serialize only conflicting resources. Construct the precise economic payload, apply canonical outbound decoding, check equality with certified terms and the current cumulative reserve transition. Bind client identity and allowed non-economic session substitutions. Validate read stamps, authority, monotonic deadline and slot exactly once. Atomically persist the intent and consumption before the first possible send through the dedicated custody log. Ordering is durability before emission. A journaled pending intent on recovery is potentially sent unless independent evidence excludes delivery.

**Emit.** The sole fenced transmitter rechecks current guards, epoch, cancellation precedence and deadline immediately before each operation capable of initiating or completing transmission. Order revoke versus transmission by a shared admission gate at irreversible handoff. A revoke ordered earlier forbids a new handoff. A later revoke starts protection of already possible exposure. Bound queue residence and ensure no deferred unguarded retry. Separate evidence for no bytes possible, accepted prefix, full write, observed outgoing wire, venue rest and final keeper result. Local acceptance proves no venue effect. Consume a client key once. A provable pre-write refusal may unwind its reservation by an exact transition.

**Advance.** Track byte offset on a single valid transport and immutable frame. Resume the unaccepted suffix only under the transport's exact retry contract. Retain the buffer when TLS requires retry with identical arguments. A timeout, lost session, invalid suffix or expired partially transmitted frame causes isolation of that stream and reconciliation of possible delivery. Never replay a suffix on a fresh session. Before retransmission capable of duplicating exposure require definitive nonexecution or keeper-enforced idempotency covering the original attempt. An uncertain acknowledgment, stale status or terminal label cannot release resources. Apply late allocations, rejects, no-echo outcomes, cancels, corrections and settlement in causal order. Recompute residual rights, repricing, hedge and cancel triggers on every change. Trigger dependent repairs immediately.

An interrupted search preserves every valid armed region, preparation and proof. A completed funded hold replaces only its certified scope, initiates required cancellations and retains outstanding exposure. A policy owner's failure cannot destroy independently resident execution, custody or cancellation authority.

**Market-only trace.** Let an armed scope cite market version \(m\), semantic root \(s\), law program \(k\), custody root \(b\) and generation \(g\). A new event \(m'\) changes a linked upstream price while \(s,b\) and the archive cursor stay fixed. Ingress sets the potential-effect stamp. The ordered market owner publishes \(m'\) and its crossing. The compiled conditional law \(k(m')\) and companion stamps either establish the new branch inside the proved region or fence the old branch. In parallel the same edit reprices the affected rows and open candidate predicates. A valid existing branch exercises through its own slot. A newly optimal region can publish \(g+1\) even if no branch exercised. If custody changed during pricing, rebase only affected rights before activation. A reverse move before confirmation encounters the first exercise's pending liability. It may take a second branch only from that residual state. Offline audit verifies whichever ordering actually reached custody against its cited evidence, live reserve state, and exact certificate without forcing live execution to journal internal scheduler arbitration.

### VII.2 Resource governance and operation costs

Use one host-wide quota authority covering every account, route, endpoint, burst, volume tier, publisher pacing and throttle window. Use the `QuotaRight` of §X.2. Compile all overlapping limits, reserve cancellation and hedge capacity, distribute disjoint credits to hot owners and atomically spend against every applicable constraint. Feed dynamic limits back before reuse. Reclaim by attested expiry or surrender. Urgent cancels, hedges and expiring profitable takes preempt background work. Allocate remaining requests by marginal funded gain or VoI per scarce quota vector under the joint constraints. No self-inflicted limit breach. Maintain direct authenticated sessions, independent writable queues, reserved emergency transport and proximity. A blocked sibling yields without delaying others.

Allocate bounded precommitted pools for hot slots, journal writes, dispatch, recovery and outcome drains. Size by the admitted burst envelope and measured service curve, including failover. Preallocate wider exact specializations by certified range. No heap allocation or destruction, general serialization, archive drain, disk compaction, lookup RPC, handshake, training, neural inference, global solver, recovery traversal or waiting for an unrelated queue in the compiled reaction lane. A novel uncompiled range fences the dependent action and invokes immediate compilation. Count the missed opportunity. Never round away overflow or silently suppress load.

The following costs are binding design bounds in work units. Let \(b\) be changed bytes, \(N\) indexed entities, \(d\) affected entries, \(e\) traversed incidences, \(o\) delivered output, \(h\) causal support actually consulted, \(w\) factor width, \(a\) domain size, \(k\) compiled guard operations, \(j\) conflicting resources and \(r\) recovery suffix. Charge bit complexity of exact operations, amplification, validation and output separately. A fixed-width cost assumes a proved range.

| Operation | Required work and storage discipline |
|---|---|
| Ingress, dispatch and capture | \(O(b)\) decode and durability, direct slot dispatch, append once per ordered event. Bounded page rings and asynchronous sealing |
| Book, queue, clock and interest | Direct indexed cell read. \(O(\log N+d+o)\) per ordered range edit or boundary query plus affected index updates. Path storage proportional to sufficient state and retained evidence |
| Semantic routing and change | \(O(\log N+o)\) routing. Direct edge edits \(O(\lvert\Delta D\rvert)\) with interned adjacency. Charge affected closure, new bytes, model operations and changed outputs explicitly |
| Invalidation and membership | Indexed lookup plus \(O(d+e+o)\) on visited incidence, plus ordered-index maintenance. Constant stamp to fence an indexed ancestor. No scan to discover a change |
| Prediction and discovery | Direct state read plus actual affected tensor operations, indexed search and complete output. Symbolic block lookup and output enumeration timed separately. Training charged to changed training state outside service |
| Factored law, support and separation | Per affected finite bag \(O(a^{w+1})\) times factor evaluation cost, or actual symbolic circuit work. Record induced width, touched messages and open node count. Unbounded domains require analytic coverage or checked refinement |
| Portfolio and proof | Sparse changes, affected factorization fill, pivot work, generated cuts, verifier proof size and genuinely coupled search. General global search can be exponential. Persistent resumable frontier and local certificates are mandatory |
| Publication and subscription | Root and cursor exchange constant size. Validate \(O(h+j)\) direct stamps plus changed pages, participant messages and indexed insertions. No all-consumer acknowledgment |
| Exercise and custody | Indexed event routing plus affected guards, \(O(k+j+b)\) per prepared transition with bounded direct rights, incremental reserves, wire bytes and dedicated durability. No work proportional to historical receipts, total universe or unexercised fill subsets |
| Recovery and upgrades | Root attachment plus required working pages, \(O(r)\) successor applications at their actual costs, pending obligations and fencing. Migration off the serving path. Offline replay proportional to the recorded causal work |

Bound memory by live distinct state, nonreclaimable obligations, sufficient path statistics, active proof frontier, admitted bursts and bounded pinned generations. Keep cold evidence and inactive immutable pages addressable outside resident memory. Pre-size isolated capacity for full active workloads and serve demand without age-proportional decoded queues. No finite machine promises constant work for unlimited input, arbitrary fan-out, unrestricted program equivalence or arbitrary exact global optimization. Such lower bounds require exact symbolic sharing, provisioned parallelism, independent serving certificates and explicit measurement. They grant no coverage exemption.

### VII.3 Physical obligations

| Boundary | Binding measurement under peak workload |
|---|---|
| Individual decode, book and fast canonical transition, risk test and cancellation trigger | Nanoseconds to single-digit microseconds p99.9 |
| Compiled trigger | **Below 50 µs p99.9** incoming wire through view, reaction, exact check, durable custody and actual outgoing wire emission |
| Menu, credal and joint portfolio | Sub-second end to end over the complete universe, down to sub-millisecond incremental maintenance including assembly and actionable publication |
| Semantic index and full-universe discovery | Microsecond-scale indexed traversal and query, reporting result materialization separately |
| Standing numeric transition | Nanoseconds to single-digit microseconds |
| New clause, listing and repricing | Microseconds to sub-millisecond per clause, low single-digit milliseconds p99.9 for a novel multi-clause contract through live pricing from receipt |
| Exact controls | Nanoseconds to microseconds per check p99.9, recording complete proof costs |

Reserve capacity from arrival envelopes \(A_i(t)\) and guaranteed service \(S_i(t)\). Require sustained service above sustained arrivals and buffers covering \(\sup_t(A_i(t)-S_i(t))\) including bursts and repair. Bound queueing by the horizontal arrival/service deviation. Include durability, interrupts, contention and failover. An envelope violation is an operational failure, never permission to drop work or exclude it from the denominator. Measure p50, p99, p99.9 and maximum by venue, path, size, regime and burst. Record source, ingress, first usable, invalidation, comparison, reservation, durable admission, first and final wire byte, rest, acknowledgment, cancel, allocation and recovery with clock errors. Use the decisive incoming frame's first wire arrival through final outgoing byte for the strict budget, also record serialization and last-input-byte latency. Missing emissions are reported with their causes and opportunity windows. IPC, socket readiness and model runtime cannot substitute for the endpoint. Report incumbent response, remaining optimality gap and time to global closure separately.

## VIII. Durable continuity, recovery and replay

### VIII.1 Persistence contract

~~~text
Era = (mandate_history, account_inceptions, keeper_namespaces, prior_era_links)
Checkpoint<T> = (root:Root<T>, era, schema, code, dependency_versions, frontiers,
                 continuation_state, write_epoch, durable_offsets, successor_cursor,
                 in_flight, retry_ledger, clock_model, migration_proof)
JournalEntry = (stream, epoch, sequence, prior_hash, commit, causal_parents,
                visibility, payload_ref, payload_hash, length, integrity)
Seal = (segment_id, ranges, byte_count, checksum, preceding_seal, index_root)
Handover = (old_writer, new_writer, final_commit, checkpoints, read_cursors,
            pending_intents, inherited_rights, revocation_record, activation_record)
~~~

Keep immutable, checksummed, content-addressed pages behind every root. Each owner publishes a recoverable checkpoint with an exact successor stream continuously. An acknowledged state change must survive its declared crash domain through a durable root or retained successor records. A cold archive never sits on the path from new evidence to authorization. Protect raw ingress in dedicated persistent capture buffers with independent draining and failover, and bind intent evidence by durable identifiers before transmission. Maintain separate bounded durability queues for capture, prediction issuance and custody. The custody journal commits critical records including the causal witness needed if archive sealing lags. Deduplicate the same immutable record when sealing. Protect custody history regardless of market retention.

| Owner | Sufficient restart state beyond the current visible result |
|---|---|
| Acquisition | Protocol negotiation, decoder state, partial messages and documents, subscription generations, pagination, pins, reference closure, holes, membership, ordering, quota windows and retry identities |
| Market | Current cells, origin and queue identities, sequence continuity, shadow depth, path summaries, ordered pending deltas, scheduled samples, transient trigger delivery and outstanding gaps |
| Meaning | Corpus, bindings, partitions, evidence strata, open interpretations, issuer succession, references both ways, factor roots, trials, effective times and watch indexes |
| Intelligence | Exact public support, filters, model and optimizer state, training and issuance frontiers, unscored forecasts, calibration evidence, open tickets, random streams, revisions and causal interventions |
| Portfolio | Opportunity generators, population predicates, incidence, sparse matrices, primal and dual witnesses, proof regions, unresolved separators, successors, continuation, incumbent and all interrupted work |
| Policy and reaction | Serving generations, predicates, current nodes, occurrence counters, queued crossings, prepared templates, validity fences, cancel obligations and lifetime of every inherited right |
| Custody and transmission | Opening, every posting and statement, terms, fee accumulators, epochs, lots, reserved and consumed units, orders, fills, escrow, cumulative losses, uncertain emissions, byte offsets, transport and reconciliation keys |
| Common runtime | Commit decisions, ownership fences, readers, coverage and dependency indexes, clock boundaries, durable cut points and artifact manifests |

Dropping a field requires a proof of exact reconstruction within the attachment bound or continuation equivalence. A valuation cache without its negative dependencies, a model without outstanding forecast history, a net balance without in-flight claims and a terminal order status without pending allocation evidence are invalid checkpoints.

### VIII.2 Bounded attachment and failover

Set for each shard a maximum retained uncheckpointed suffix \(B\), guaranteed repair rate \(\mu\), sustained incoming rate \(\lambda<\mu\), burst bound \(\sigma\), and maximum root access, authority and validation time \(t_0\) in the provisioned envelope. Require a durable checkpoint or synchronized standby before exhausting the suffix buffer. For backlog measured at attach start and worst additional arrivals \(\sigma+\lambda t\), require catch-up time bounded by
\(t_0+(B+\sigma+\lambda t_0)/(\mu-\lambda)\)
in consistent units of actual work. Charge bytes and operations by worst covered cost, including in-flight work. Prove and report these bounds per workload. A receipt-count limit alone is insufficient. Keep a ready standby serving through protected handover when an obligation expires sooner than cold attachment permits.

A new process maps current roots and subscribes at the paired cursors. Restore obligations first, verify evidence and idempotency, apply the bounded tail and handle clock crossings during downtime. A new strategy attaches to current market, meaning, intelligence and custody publications without reconstructing their histories. A broken projection triggers local root replacement with sufficient path state. A correction reaching into old evidence invalidates its dependent results while the owning mechanism resolves it. Unaffected authority serves throughout.

During an upgrade the incumbent remains the sole writer. The successor computes a verified migration of immutable state alongside it and shadows only the continuation needed to attach. Require \(q'(m(s))=q(s)\) and \(m(T(s,e))=T'(m(s),e)\) for every conserved query and unchanged transition. For deliberate semantic changes bind old and new contracts, invalidate precisely the changed conclusions and re-establish dependent authority. Migrate pending commitments under their original terms. Retain historical binaries and manifests for their recorded protocol epochs.

Transfer by committing a final source cursor, pending obligations and epoch increment in one fenced ownership transaction. Revoke old spend and transmit capability at the enforcing boundary. Verify the successor has installed every outstanding protection before it acquires fresh spend. A failed incumbent is fenced by an intersecting authority quorum and revocation of its transmission rights. Process death suspicion alone cannot transfer authority. During ambiguous partition retain protective rights only where exclusion is established. Resolve in-doubt writes first. Rollback is a new forward transfer from current state to a verified compatible implementation. Restoring old cash, old grants, stale calibrations or a previous era is forbidden.

### VIII.3 Permanent evidence and reconstruction

One continuous recorder owns the logical tape across epochs, with independently sequenced physical partitions. Record raw bytes, sequence and timing, causal parents, declaration evidence, cited evidence digests, weights, model and exact versions, exact certificates, authority transfers, economic attribution, grants, intent bytes, observed transport, all keeper results and corrections. Keep digest-to-bytes resolution, code identity and the deterministic arithmetic environment. Preserve a canonical historical order consistent with causality and observed conflict decisions. Use the lexicographic durable origin coordinates to break ties among commuting inputs at reconstruction. A recorded total order never licenses observation of a record that had not become available.

Reserve nonreusable sequence ranges durably. Frame with lengths, checksums and predecessor links. Seal segments with independently verifiable manifests, flush data before publishing a seal, verify all closed bytes in clean isolation and replicate across the required failure domains. On abrupt loss recover valid committed frames, repair any damaged replica from independent durable records and account explicitly for every reserved hole. A torn uncommitted tail cannot consume a sequence again. Loss of a required record is a failed outcome and a local fence. On stop finish accepted durable writes and seal promptly. No backlog of unrelated derived computation participates.

Cold reconstruction may start at the era opening and read all evidence. It executes the canonical fold over recorded external evidence, custody intents, and venue outcomes to reproduce identical views, positions, obligations, postings, and reconciled cash (0 residual), and independently re-verifies every emitted policy's, order's, and forecast's exact-kernel certificate and causal (no-hindsight) validity against its cited evidence. Pure transitions remain deterministic on fixed inputs; live asynchronous scheduling, solver interruption timing, and thread-race outcomes are execution gauge, never serialized or journaled to make replay re-enact live decisions. Feed original external outcomes into replay at their observed causal positions. Prevent external transmission in replay. Compare separately against independent kernel checks and actual statements. Counterfactual branches share the prefix and diverge explicitly at changed interventions. They cannot inherit factual fills conditional on different orders.

## IX. Production authority and economic closure

### IX.1 Economic trace

~~~text
Opportunity = (id, acts, discovery_reads, eligibility_intervals, updates,
               alternatives, resources, continuation, binding_constraints)
Comparison = (id, opportunity_set, hold, incumbent, candidate, paired_bounds,
              rate_bounds, global_gap, law_refs, proof_refs, clocks, blockers)
Outcome = (comparison, policy_ids, exercise_ids, intents, observations,
           keeper_events, postings, open_exposure, release_measure,
           net_cash_by_asset, realized_growth, calibration_updates)
Release = (source_root, revision, verification_graph, binary_hashes,
           schema_versions, publication_time, eligibility_time, activation_events)
~~~

Persist relations many-to-many by exact identity. A combined action may discharge several opportunities. Allocate economic attribution once by conserved lot and posting keys. Preserve all opportunities including zero authorized size, losses, rejected, expired and blocked actions. A refusal records the responsible dependency, first possible and actual knowledge, remaining window, critical operation and reason. Distinguish an economic loss to hold, lack of authority, incomplete proof, implementation delay, no fill, adverse execution and reconciliation failure. Attribute each stage with its own timestamp and a joined trace. Feed outcomes and regret back to discovery, pricing, control and calibration without hindsight leakage.

Continuously publish by revision, origin, venue, asset class, action and population the executable depth once, book age and coverage, law coverage, bracket and gap, shadow prices, priced actions, qualification intervals, grants, emissions, acknowledgments, fills, cancellations, slippage, realized net cash, cash per elapsed hour, principal still encumbered and release times. Include full denominator, losses, active positions, contingencies, reserve sufficiency, true stage latencies and live-versus-shadow differences. Include coherent source publication, complete eligibility, activation delay and active artifact hashes. Persist machine records on the permanent tape and human-readable outcomes in `docs/NORTH_STAR_AND_REALITY.md` at reporting time.

A scope is operational when current required evidence is covered, protection and custody are functioning and a valid funded response or timely certified comparison exists for each relevant change. Separate valid still-current hold, no new information, impaired coverage, stalled comparison, unarmed qualifying policy, wire failure and untrusted custody. Track oldest unresolved event by potential reach, time to expiry, guard coverage, relevant publisher age and complete opportunities missed. Trigger immediate owner-local repair or fenced failover on loss of capability. A process heartbeat, increasing counter, fresh empty menu, fast RPC or successful build cannot assert availability. No fault permits blind restart loops that repeat an unbounded recovery.

### IX.2 Continuing operation

Keep full-universe shadow pricing alongside funded execution and independent reconstruction. Use common inputs, the same kernel and distinct outcome identities. Measure actual contact to refine conservative queue, selection, impact and delay laws. Run the live mandate on verified scopes without waiting on unrelated historical, semantic, statistical or formal work. Every relevant bound and safety condition still applies. A release may serve only its verified capability. Expansion of hosting, direct access, proximity, storage or training compute must come exclusively from reconciled after-fee growth with strictly positive incremental realized log-growth rate net of its full cost. Account for displacement of trading capital. Retain receipts and attributable comparisons, reassess continuously and stop uneconomic spend. Projected performance alone cannot finance expansion.

## X. Permanent jurisdictions and shared decisions

These are offices attached to objects. Session names, process boundaries and machine placement confer no ownership. Each office owns its transition, persistence, dependency completeness, canonical fold-replay and certificate-verification evidence and proof that its named consumer actually uses the result. A consuming office owns the receiving code in its jurisdiction. Both sign the typed contract and a common end-to-end witness before either can claim delivery.

| Office | Exclusive write jurisdiction | Required consuming effect |
|---|---|---|
| Architecture and integration | Common interface schema, ownership registry, composition invariants, dependency retirement and end-to-end economic trace | One timely joint comparison consumed through exercise, reconciliation and actual capital recovery at full scale |
| CI, release and live operations | Verification graph, artifacts, deployment, service recovery, transfer orchestration and incident restoration | Each eligible revision reaches the ordinary serving path with verified identities, continuity of obligations, effective protections and advancing economic comparisons |
| Evidence and membership | Protocol ingestion, source ordering, identity, complete populations, external acquisition, continuity and gap reach | New and withdrawn entities reach market, semantics and all open subscriptions, including previous empty results |
| Market state | Ordered public book and observation operations, lifecycle, path summaries, releases and origin identity | Direct coherent cells and crossings drive guards, law changes and pricing without a strategic intermediary |
| Meaning | Reference requirements, authority, reader questions, grounding, compiled terms, relations and semantic invalidation | Factors enter exact support and predictive valuation and revoke affected policies before recompilation |
| Intelligence | Shared weights, learned state, causal laws, predictive discovery, issuance, scoring, calibration and training | Every valid law, withdrawal and novel dependency changes the appropriate comparison and compiled region |
| Exact foundations | Pure canonical transitions, declarative evaluators, verifier, proof types, extraction, refinements and theorem register | All consumers invoke one checked transition and receive usable witnesses or counterexamples |
| Portfolio | Action generators, persistent menu, joint optimization, continuation, resource demand and economic selection | A complete funded candidate with exact residual and gap reaches policy preparation, including a better use that displaces a standing right |
| Contingent execution | Guard compilation, prepared branches, generation activation, transient crossing delivery and reaction scheduling | Certified transitions reach custody within validity and survive independent strategic interruption |
| Custody and capital | Private event application, ledger, joint reservations, admission, durable intent, exact reconciliation, recovery and discharge | Every sent payload spends one right and every confirmed release wakes all eligible competing uses |
| Transport and quota | Authentication, outbound protocol framing, rate rights, connection ownership, irreversible handoff, byte progress and delivery evidence | Custody's exact intent reaches the physical wire once under live fences, with independent cancellation capacity |
| History and continuity | Immutable storage, record sequence, seals, root transport, repair primitives, causal replay and archive retrieval | Every office can attach, transfer and reconstruct its state with exact accounting identity and independently verifiable certificates |

A source codec preserves private bytes. Custody alone applies their economic consequences. The meaning office defines semantic training targets and consumes the shared reader. Intelligence alone updates shared weights. Market owns offered depth. Custody owns encumbrance of that depth. Portfolio owns selected economic behavior. The policy compiler owns its executable image. Custody owns permission to spend it. Transport owns evidence of transmission. Integration defines the cross-version state contract. The release office orchestrates its activation. Each authority owner commits its own fenced participant transition. History owns durable ordering, never the truth of a financial assertion.

The charter's evidence and continuity responsibility comprises acquisition, ordered markets and history. Capital and custody includes transport and quota at the transmission seam. Exact foundations supplies the single formal authority across all jurisdictions. The principal architect owns composition and resolves shared contracts within PLAN. Peers can challenge any premise. The CI and release office retains an availability incident through restoration even after a successful gate. It routes defects to their domain owners. The incident redirects another owner only on a required mechanism change, direct dependency or safety duty. Owen adjudicates changes to the operating architecture and mandate.

Every inherited dependency must name the query, permitted action, protection or replay result that deletion would change, the consuming owner and the latest instant at which that owner needs it. Remove the dependency when it has no witness. Durable history alone establishes a recording duty. A timely justified hold is valid. No required sign, trade count or apparent profit may predetermine an estimate. Withdraw unsupported behavior immediately while preserving the obligation to realize every sound capability. A milestone preserves progress within an activated assignment. Pauses and authorization boundaries take precedence.

### X.1 Typed seam law

A seam is `(schema_digest, producer, consumer_set, key_space, operations, preconditions, postconditions, invariants, invalidation_reach, latency, recovery, proof_inputs, controls)`. The products of §§II–IX fix these fields. Integration maintains a single schema definition for each crossing. A proposal changing a field or its semantic reach requires explicit producer and affected consumer agreement before crossing write boundaries. Integration resolves interface disagreement by the quotient, conservation and PLAN requirements, publishes one versioned decision and rejects incompatible changes. Only Owen changes mandates or locked outcomes. Preserve `ALLOWED_WORKSPACE_EDGES`. Within a shared crate use disjoint module paths, one editor for each shared declaration and typed producer/consumer projections. Never add a reverse dependency for convenience.

For interoperability the following refinements apply to every product.

* An unqualified entity field is a typed `Key<T>`. A continuing root field is a `Version` with a `Ref<T>`. Immutable proof, program, statement, read and evidence fields are typed references. Ordered plural events are `Seq<T>`. Collections of current objects are maps by full typed identity. Unordered predicates and incidences are canonical sets. Quantities are dimensioned rationals. Elapsed times are nonnegative rational durations. Budgets and bracket endpoints carry units and direction, with explicit extended endpoints for unbounded claims. A causal law is a measurable map from information prefix and intervention to a normalized probability kernel, represented by its certified factor or integration program.
* Topic identity is product type, key domain and schema. A subscriber sends a canonical predicate over these keys and their declared secondary indexes. A watch response binds positive matches and their complement within the covered domain. `cursor.next_sequence` is the next owner delivery in its epoch, including transaction boundaries and coverage-only changes. No reader can synthesize an omitted transition. Group deliveries apply atomically.
* `OrderCoordinate` includes protocol-defined predecessor relation, snapshot base and native bytes. `ReportedTime` carries the source clock and bounded interval or absence proof. `ValidityWitness` binds the operation, interval, complete read set and validated generations. A commit's first revision has an explicit origin or transfer record. All successive revisions increase by one within the epoch. `Prepared` at the distribution boundary means the staging record of reads, bases, edits, edges, fences, owner and commit scope. A prepared policy adds the fields of §VII. No preparation grants spend.
* Every mutating request has an idempotency key scoped by caller authority and action identity. Persist its payload digest and final result. Exact retry returns that result and its current validity status. A conflicting retry fences its reach. Atomic state change and durable result commit together. A subscriber acknowledgment permits reclamation only under §VIII. Failure to acknowledge cannot create a new economic event.
* Outbound authority is a typed chain `Candidate → PreparedPolicy → Policy → EnabledTransition → Intent → DurableIntentTransition → Transport → Outcome`. Each edge retains predecessor identity. An enabled transition carries exact inputs, branch, occurrence, slot, residual, validity and current fence witnesses. A durable transition adds the custody commit, post-state and acknowledgment of persistence. A transport record never promotes itself to a fill. Only a keeper event can do that.

### X.2 Common authority and failure state machines

The following types complete the shared boundaries. Each transition consumes the exact predecessor revision. A rejected request returns its reason and affected reach. All state-changing successes produce §III publications. An empty change with coverage progress still advances the cursor.

~~~text
Prepared = (owner, request_id, bases, reads, edits, edges, fences,
            next_roots, participants, decision_key, expiry)
ValidityWitness = (operation, read_set, covered_interval, region_transition,
                   fence_stamps, authority_epoch, proof)
PathProof = (from_cursor, to_cursor, ordered_effects, equivalent_summary,
             coverage, affected_queries, transition_equivalence)
EnabledTransition = (policy_id, node, branch, event_ids, occurrence, exercise_id,
                     observed_values, validity, reservation, binding, residual)
DurableIntentTransition = (intent, custody_version, journal_sequence,
                           durable_receipt, consumed_rights, post_state)
RightState = Tentative(preparation) | Armed(policy,node,remaining)
           | Committed(intent,residual) | Discharged(evidence)
WriteState = Unattempted(intent) | NoDelivery(proof)
           | Possible(attempt,offset_range) | Emitted(wire_evidence)
OrderKnowledge = (client_key, keeper_aliases, write_state, status_evidence,
                  allocation_set, fill_interval, fee_state, remaining_power,
                  possible_late_effects, reconciliation, finality_proof)
ReleaseProof = (right, cause, statement_versions, applied_postings,
                remaining_continuations, remaining_reserve, released_amount)
QuotaRight = (constraint_versions, cost_vector, interval, owner_epoch,
              remaining, priority, expiry)
~~~

* A right splits into disjoint children only by conservation proof. Tentative becomes armed by activation or is discarded by abort. Armed consumes into committed and the named residual atomically, or surrenders unused capacity on a fenced revocation. Committed persists until a `ReleaseProof` discharges the proved portion. A partial discharge creates a fresh residual with the old obligation identity and an incremented revision. No transition reopens a consumed occurrence.
* `Unattempted` may become `NoDelivery` on an exclusion proof or `Possible` before an uncertain write. On restart an unacknowledged intent defaults to the full possible-delivery set. `Emitted` requires physical evidence. Intersect possible executions with each authoritative observation, including a fill received before an acknowledgment. Preserve alternatives on uncertainty. A correction creates a successor with its revised admissible set and immediately fences affected uses. An empty intersection is a conflict requiring repair. A finality proof covers every remaining effect, including post-terminal fees.
* An incoming fence and a spend compete through the same revocation generation. Register relevant authority stamps at preparation. At admission acquire the conflicting local rights in canonical order and validate the full read vector within a stable interval. Commit consumption to the dedicated durable log. At irreversible transmit use one hardware or single-writer serialized handoff arbitrating both pending revocations and writes for that authority domain. It rejects changed stamps, expired clock bounds, failed rights or a missing durable receipt. A newly received potential invalidation must set the local hazard before slower dispatch. An invalidation after handoff becomes a protective event with exposure retained. Do not hold a source writer while waiting for persistence or transport.
* A source failure publishes `Fence` with its last good coverage. `Gap` requires a contiguous repair or sufficient path proof. `Conflict` requires reevaluation on current parents. `Invalid` requires a corrected input or schema. `Unavailable` requires positive evidence of restoration. `LostAuthority` requires transfer. `Exhausted` requires an isolated capacity repair and proof of complete retained state. A retry alone removes none of these conditions.

### X.3 Topic and dependency registration

| Topic family | Required key and ordered signal | Mandatory subscribers |
|---|---|---|
| Evidence and universe | Source, stream epoch, native position and revision. Declaration, reference, population differential, closure, gap or resync | Market, meaning, custody on private scope, intelligence, guard fences and history |
| Market and world observations | Origin and slot incarnation. Edited levels, path events, status, changes to validity, first releases and revisions | Intelligence, portfolio, policy guards, coverage watchers and keeper mark consumers |
| Meaning | Factor, authority and effective interval. Changed coordinates, programs, trials, relationships, law inputs and withdrawals | Exact input binding, intelligence, portfolio, custody term binding and guards |
| Prediction | Law scope, model and intervention domain. New law, uncertainty, calibration, novelty or withdrawal | Discovery, portfolio, region validity and prospective scoring |
| Resources | Era, keeper, pool, lot, capacity, quota and epoch. Every availability, conflict, consumption or release | Portfolio, custody, policy compiler and guards. Public effects alone cross into predictive features. |
| Economic comparison | Joint scope and incumbent revision. Candidate, bounds, proof and invalidation | Contingent execution, custody preparation and economic trace |
| Authority and wire | Policy generation, exercise occurrence, intent and keeper occurrence. Activation, revocation, write progress and outcomes | Reaction, custody, transport, portfolio and permitted intelligence projections |
| Time and continuity | Clock domain, watch and authority epoch. Earliest boundary, drift change, lease or transfer | Every registered owner and affected guard |
| History and release | Era, origin sequence, causal receipt, artifact and activation identity | Recorder, independent replay, supervision, attribution and recovery |

Every row also publishes into history. Publish permitted projections by explicit field selection. A downstream derived read combines all logical parents from these topics. A topic boundary does not imply an extra process hop. A hot-only delivery uses a prebound slot, fixed descriptor and retained witness. Missing subscription coverage is a production failure of the publishing and consuming seam.

## XI. Implementation consequences

### XI.1 Dependency order

This graph defines logical prerequisites for construction. Runtime dependencies follow actual published support. The graph confers no dispatch or implementation authorization.

~~~text
ontology + authority + units + clocks + formal predicates
  -> canonical event, verdict, publication, subscription and transfer contracts
  -> partitioned evidence, persistent history and exact transition primitives
  -> market roots | semantic roots | custody roots | quota and transport rights
  -> shared public state and calibrated laws + exact support and funding domains
  -> maintained opportunities, continuation and joint policy certificates
  -> compiled regions + reserved joint rights + prepared transmission
  -> atomic serving generation -> reaction -> durable admission -> actual wire
  -> keeper evidence -> reconciliation -> released rights and prospective learning
~~~

After the common definitions, each producer and consumer can construct concurrently against the specified products. Attach persistence, invalidation, consumer controls and formal obligations to each object at construction. Break runtime cycles with causally ordered publications. A scored outcome updates a later law. A new law can change the next policy. A new action creates later evidence. No component uses its own future output as a premise.

### XI.2 Disposition register

The following names locate mechanisms in the main checkout and the integrated source `e99b4be9`. The rule applies by behavior to every renamed path, auxiliary binary, failover and ordinary replay entry point. Retention requires the same proof and consumption as replacement.

| Existing mechanism | Binding disposition, owner and consuming path |
|---|---|
| `codec`, `wire`, feed adapters, source-specific catalog enumerators and manually maintained product rows | Retain byte fidelity and declared mechanics. Evidence replaces finite discovery tables and identity branches with open membership, exact source editions and reference closure. All domain consumers subscribe. |
| `capture/applier`, `intake/fold`, `ops`, `bus`, `split` and receipt-wide decision publication | Eliminate the universal permission frontier. Evidence and market owners publish independent ordered projections. Custody publishes private state. History retains a deterministic merge only for reconstruction. Delete follower progress tests from valuation, quotation, cancellation and demand issuance. |
| `book_cells`, `book_lane`, `view/market`, snapshot overlay and book polling | Retain exact contiguous cells and ordered path semantics. Replace scan, poll and global refresh dependencies by market publications directly to execution, intelligence and portfolio. |
| `catalog`, `reading/semantic/wire`, `Factors` and `FactorsSince`, repeated pins and local semantic replicas | Meaning owns one interpretation and history of revisions. Complete §IV snapshots, changes and fences through both pricing and exact consumers. Delete independent interpretation, duplicate listing walks, semantic range queues and decision-side System One state. |
| `decide`, `Tally`, `Replica::new`, `recover_live_gap`, `history`, `moved`, `last_decided_cut` and tape-keyed publication | Replace startup with §VIII attachment and all scheduling with dependency or boundary events. Integration removes catch-up barriers, historical seed verification on participation and cut-based generation identity. Retain lossless historical decoding in independent reconstruction. |
| `observation`, `upstream`, `markout`, `fills`, `reward`, `sleeve`, `bootstrap`, `latent` and `zstar-state` | Intelligence absorbs valid sufficient statistics and live economic signals into one causal law graph. Delete duplicated history processing, disconnected trainers, fixed priors masquerading as evidence, literal exposure rosters and independent marginal price haircuts. Preserve incentives and exact obligations under their terms. |
| `menu`, `world`, `joint`, `credal`, `rfq`, `proposer` and separate economic action engines | Portfolio retains exact native identities, factor constraints, sparse search and economically effective actions. Replace full rebuilds, global hashes per update, Cartesian joins, branch-local funding and sequential action-class allocation by §V and incremental commitments over canonical ordered keys. |
| `exact`, `view/state`, `admission`, `clearing`, `wallets` and shell-side fee or exposure calculations | Exact foundations retain proved transitions and lift every remaining canonical decision into one extracted kernel. Custody applies its results. Delete duplicated admission, scalar free-balance shortcuts and any unchecked serializer-derived economics. |
| `conditional`, `reaction`, `hot_path`, `execution/ignition` and process-local grants | Contingent execution retains valid compiled reactions. Replace strategy-lifetime rights, cut-wide revocation, incomplete bundle preparation and timeout-issued hold by independently resident generations and guarded residual transitions. |
| `capture/orders`, order catalog requests, governor, general submission queues and archive-coupled durability | Custody prebinds economic authority and owns durable admission. Transport owns direct sessions, clock checks, quota and byte progress. Delete exercise-time lookups, read-only risk round trips, shared archive drains and sibling blocking. |
| `tape/live`, checkpoint timers, `handoff`, per-tape recorder services, replay and release scripts | History retains one permanent logical recorder and crash-safe checksums. The release office replaces stop-and-rebuild, fresh-era restarts and unfenced takeover with maintained roots, serving handover and forward rollback. Replay invokes the same kernel and causal consumers. |
| Old standalone valuation, legacy Python economics, parallel risk simulators, duplicated protocol versions and shadow soundness paths | Remove every alternative production authority. Keep historical artifacts by immutable identity for recorded eras. Shadow and adverse controls use the canonical transitions with distinct external-effect sinks. |
| Revision-wide verification queues, superseded jobs and operational status based on process liveness | The CI and release office binds release eligibility to complete content-addressed obligations, exact artifact identity and independent cold reconstruction. Reuse only identical verified inputs and outputs. Supersede obsolete work without canceling useful shared dependencies. Measure publication to eligibility against 7.23 seconds. Availability follows §IX. |

A replacement is complete only after the ordinary consumer exercises it, the former dependency is physically absent, recovery uses the new state and cold reconstruction agrees. A wrapper around a serial reader, a fast cache replenished only by a global fold, a parallel replica under another service name, a decision thread polling a tape cursor, a second verifier or an optimizer that regenerates unaffected rows violates this constitution. Retire superseded production code, adapters, configuration, services and tests asserting obsolete behavior in the same consumer migration. Preserve regression witnesses by expressing them against the new contract. Historical artifacts remain isolated from current authority.

## XII. Completeness and adjudication

### XII.1 Binding source map

This constitution realizes [PLAN.md](PLAN.md) as read in the main checkout, SHA-256 `1d9bba7e721342a01ef4d786be9a754ba95d4a2b55e7a71b2e71e79444ded2fc`. The locked outcomes are [docs/ACCEPTANCE.md](docs/ACCEPTANCE.md), SHA-256 `976f8275421fa26b0689dc18496d4b68ab075059e86c633b02f9de38700358df`. All their clauses and named live floors apply in full. These references bind requirements, never a list of supported instances.

| PLAN obligation | Realization and distinguishing test |
|---|---|
| I mandate, rate, continuation, common law, realized growth | I, V, VI, IX. A one-off gain at equal rate, overlapping occupation and early release must alter the correct comparison without counting external cash. |
| II quotient and nine owned products | II, X. An update distinguishing previously equal prices must survive compression. Reordering gauge changes preserves economics. |
| III identity, causal reads and five propagation rules | III, X. Insert into an empty range during subscription, retract an old edge, change only time and attempt a late resurrection. |
| IV independent execution domains, acquisition, interpretation and prediction | IV, VII, VIII. Stall unrelated interpretation during a crossing. Inject a relevant amendment and prove immediate exclusion. |
| V action space, maintained state and joint selection | V, VII. Reorder native batches, merge and split factors, withdraw and restore funding without a tick, and interrupt before and after a funded incumbent. |
| VI exact authority, custody and one bankroll | VI. Compare every prefix with keeper evidence through shared partials, late fees, migration, liquidation and release. |
| VII independent generations, five exercise steps, budgets and isolation | VII. Publish twice on identical evidence, fire on market-only change, race revocation with transmission and measure the actual boundary. |
| VIII sufficient state, transfers, capture and replay | VIII. Kill an owner between each durable transition and its acknowledgment, migrate with live obligations and reproduce the full recorded history. |
| IX seven mandatory substitutions and economic closure | IX–XI. Demonstrate all old dependencies absent on live, failover and replay paths and trace actual net capital released. |

### XII.2 Locked outcomes and required evidence

| Outcome | Binding sections and required completion evidence |
|---|---|
| Meta 1–5 | I–III, VI, X. Behavioral quotient, gauge invariance, open declarative extension, positive world semantics, one realization, causal parity, mandate continuity, tier isolation and full exposure across restarts. |
| Foundation 0/A | II, VII–XI. One trunk, no duplicate authority or redundant runtime machinery. Prove lossless read-only and trading capture under peak load, bounded resources, forced power loss, clean shutdown, verified seals, no sequence reuse, detection and repair of upstream gaps. Apply the full formal and replay gate. |
| B1 | II–IV, VI–VII. Entire reachable membership, primary artifacts, full depth, observable global evidence, clocks, lifecycle, release revisions, all private and public protocols including errors. Apply every instance floor below. |
| B2 | VI, VIII. Every keeper scope from inception through all restarts and retention changes, one term per posting, zero residual, zero unexplained conflict and zero uncovered window. Automatic local halt and verified restoration. |
| B3 | III, VII. Shared dynamic pacing with zero self-inflicted breaches, measured clock uncertainty, full latency distributions, external compression, hot-path isolation and physical budgets. |
| C1 | V–VII. One pure exact verifier, path and maintenance safety, global supports, nonlinear pricing, calibrated downside, all-prefix reserves, exact post-grid checks and every positive and forgery control at required speed. |
| C2 | I, IV–VII. Every admissible action and joint opportunity at full scale, exact structural and statistical coupling, endogenous funding prices, priority, recourse, measured recovery and counterexamples consumed. |
| C3 | VII–IX. Whole-population shadow capacity and persistent reporting, deterministic loopback and independent venue drills, standing-authorized live positive-growth acts, actual execution and zero-residual conservation. |
| D1 | III–IV. All languages, media and transitive references with immutable spans, bidirectional closure, arrival-order independence, indexed routing and exact affected deltas. |
| D2 | IV. Owned deterministic bounded structural extraction, no autoregressive generation, unseen-venue and unseen-form transfer, measured latency. |
| D3 | II–IV. Positive exhaustive partitions, equivariant scoring, calibrated full alternatives, provenance noninterference, exact lowering and deterministic repetition. |
| D4 | IV–V. Every reachable contract and deterministic settlement, every discrepancy resolved, wall soundness by kind, inferred failure priced, tick-zero amendment and listing response. |
| E1 | II–IV. Single joint model with causal isolation, exact structural fidelity, update equivariance, fork invariance, novelty and joint training from first evidence without prior fills. |
| E2 | I, IV–V. Tick-zero meaning, intervention dynamics, policy-conditioned fills, complete bidirectional discovery and iterative continuation reasoning with funded stopping. |
| E3 | IV, IX. Durable prospective issuance, prequential scoring, anytime-valid joint and subgroup significance and coverage, realized incremental advantage over market and exact-only benchmarks across unseen regimes and scales. This longitudinal result does not gate first contact. |
| F1 | II–VIII, XII. Every canonical and capital-bearing transition refined. Every byte seam checked. Every exported pillar and hypothesis bound to the ontology. Filesystem-complete axiom audit. |
| F2 | I, IV, VII–IX. Earned expansion, measured race wins and unattended continuity, continuously co-trained strongest ownable weights and repeated reconciled 100× growth with actual costs and recovery. |

**B1 verification populations.** Include Kalshi's entire reachable market, order group, batch, benchmark, RFQ, fee, transfer and subaccount universe. Include PMUS straights, combinations, incentives, RFQs, both sides, no-echo lifecycle, per-level fees, caps, rebates and activity. Include IBKR full reachable contracts, keeper hypotheticals, depth aliases, financing, positions, exercise and atomic multi-leg protocols including ForecastEx, CME Event Contracts and OPRA/XSP verticals. Include Coinbase wallets, spot, regulated derivatives and perpetuals, user stream, L2, cash transfers, quote- and base-sized commissions, margin, liquidation and nullable and 403 replies, with spot and FCM overlap resolved. Include BLS, SEC EDGAR, NWS, ForecastEx, CME, CF Benchmarks, Cloudflare NTP and USDC/Base. Include every referenced authority and rail, non-executable international feeds, global books, rates, equity, FX, physical and on-chain streams, regulatory and judicial information. Coverage means every surface listed in B1 as it evolves.

**Formal evidence.** Maintain a machine-checked row for each theorem and premise binding its ontology proposition, domain, dimensions, quantifiers, stratum, force, party, passage or proof, governing versions, as-of interval, dependency trace, executable function, arithmetic resource conditions and consuming claim. A changed premise revokes its uses. Bind the canonical realization and selection results, world schema, evidence, laws, custody, release and growth proofs to their actual inputs. A theorem over a supplied finite model needs a separate projection and coverage proof. Mathematical possibility, empirical correspondence and verified executable refinement are each necessary at their own boundary.

Use [ontology](docs/ONTOLOGY_SPEC.md), [mathematical contracts](docs/mathematics.md), [mathematical foundations](docs/MATHEMATICAL_FOUNDATIONS.md), [formal foundations](FORMAL_FOUNDATIONS-v3.md), [System One](docs/SYSTEM_ONE.md), [economic certificates](docs/ECONOMIC_CERTIFICATES.md), [market law certificates](docs/MARKET_LAW_CERTIFICATES.md), [canonical Lean world](lean/SemArb/World), [realization](lean/SemArb/Realization) and [S1](lean/S1) under their stated hypotheses. Bind new operations to the same register. Empirical language accuracy requires independent settlement evidence. A checked implication alone supplies no evidence of its premises.

**Release evidence.** After the final coherent edit one full `xtask gate` must establish zero-warning release Clippy, all workspace tests, `aarch64-unknown-none`, dependency isolation, Charon and Aeneas parity, `lake build`, complete `Audit.lean` coverage of every module, theorem, definition and opaque, and canonical state-fold, custody-reconciliation, and certificate-audit replay verification on real evidence. Permit only `propext`, `Classical.choice` and `Quot.sound`, with zero `sorryAx`. Bind manual and supervised builds to identical obligations. Each verification node commits to the exact inputs, dependency results, tools, flags, environment, real data, scope, outputs and proof identity. A final change invalidates its dependent closure. Preserve independent cold reconstruction. Verify activated binary hashes, authority and continuity separately. Report final commands, exit codes, changes, measured distributions and anomalies tied to exact revisions and inputs. Record construction, integration, operating performance and reconciled results separately. Passing the gate cannot close an economic outcome.

### XII.3 Required falsification controls

Use recorded positive and adverse inputs through the real consuming paths. Fault injection changes the named causal event while preserving its authentic context. For deterministic loopback intercept only the external transport at the final boundary, with zero Internet calls in unit tests. Independently exercise live sandbox, demo or read-only validation for each venue. A missing sandbox affects only its own validation.

1. Attach a new source, language, protocol and rule without economic code branches. Exercise arbitrary population size, missing pages, new members, duplicate declarations, conflicting amendments, retirement, reentry and independent parent changes.
2. Compare incremental and cold roots after every kind of change including no-op provenance updates, absent-to-present reads, correlated evidence, novel observations, clock-only boundaries, sequence gaps and restored coverage. Verify each causal read and forecast against the knowledge available then.
3. Demonstrate a qualifying action, economically adverse rejection and expired refusal. Deliver a transient crossing during a stalled unrelated compiler, a failed optimizer and a saturated archive. Repeat with a relevant fence, joint resource withdrawal or unknown gap. Require correct action in the independent case and immediate inhibition in the dependent case.
4. Prove all reachable ordering controls including simultaneous shocks, repeated crossings, cancel races, unconfirmed releases, delayed commissions, stale status, partial transmission, duplicate retries, no echo, delivery, conflicting amendments, clock drift and account mismatch. Compare every successor and reserve with authority. Verify cancellation at zero free cash and independent sibling service.
5. Refute forged basis, coverage, wrong-system, off-grid, price-improvement, fee evasion, split reserve, tail, knot, missing world, omitted action, omitted no-fill, downside decoupling, conditioning and path-liquidation claims. Include a graded counterexample to Boolean reduction and a jointly profitable combination whose proper subsets fail.
6. Reconstruct identical state-fold views, prospective prequential scores, reconciled cash, and independent exact-kernel certificate verdicts for every emitted act from the tape. Measure every opportunity through actual outgoing wire, keeper outcome, net cash and capital recovery across full sustained populations. Prove deterministic fault recovery, forward rollback and uninterrupted handover with no duplicated authority.

### XII.4 Decisions and limits of authority

* The single normal fold of the ontology is the logical composition of canonical transitions. The independent owners and their recorded causal order realize that composition. Full history is an audit input. Participation requires complete relevant state.
* The pure kernel owns the semantics of state changes. Imperative shells own I/O, scheduling and faithful storage. Every decision-bearing decode, encoding and state update carries a refinement obligation.
* The complete universe is an open quantified domain. Scope bounds apply only when proved from that domain. Constant-size materialization of arbitrary outputs and unconditional bounded-time exact optimization of arbitrary instances have no general proof. Enforce the physical budgets and report any failure at actual scale. A bound on an incumbent never asserts closure of the optimum.
* Full balances, uncertainty coverage and execution permission are separate. No probability, rate target, multiplier ambition or retrospective success creates new authority. No implementation owner may amend an economic rule to meet a deadline.
