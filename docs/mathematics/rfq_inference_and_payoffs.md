# RFQ inference, inventory pricing and legal-payoff differences

The useful claims are conditional identification of execution, inventory-dependent marginal prices, subadditive reserves, information-directed learning under an explicit observation model, and executable payoff dominance. Public timing correlation, raw message counts and approximately equal quoted prices do not establish their stronger proposed conclusions. The proofs below distinguish these statements. They are analytical proofs; no additional Lean verification is claimed for this file.

## 4. RFQs and market microstructure

### 4.1 When public observations identify execution

Let z be a complete native history, O(z) the public observation, and F(z) the requested fill label. An exact public decoder `g` with `F=g∘O` exists **if and only if F is constant on every observation fibre**:

\[
O(z_1)=O(z_2)\Longrightarrow F(z_1)=F(z_2).
\tag{1}
\]

Necessity follows by applying g to the common observation. For sufficiency, assign to each observed o the common F-value of its compatible histories. This proves the criterion, including its limitation.

Consider two non-obscured RFQs for the same contract. Both disappear; one public trade with the matching contract, price and size appears. In history z₁, the first RFQ executes and the second is cancelled; in z₂, their roles reverse. Without a source-provided RFQ/trade join, their public observations coincide but the first fill label differs. Even one nearby print could instead be an unrelated trade. A subsequent constituent hedge can likewise be a dealer hedge, another customer's execution or an inventory adjustment. Timing and sign correlations alone violate (1).

There is a constructive, source-grounded exception. Current Kalshi Communications documentation says that, for an **obscured** RFQ, execution reveals the creator's normal ID to observers, whereas closing without execution preserves the placeholder. For non-obscured RFQs, the normal ID appears under either outcome. Subject to that source version, observer role, complete matched lifecycle and obscuration evidence, the reveal transition identifies execution status. It does not identify accepted price or size. The same documentation supplies `QuoteExecuted` with RFQ, quote and order identities to the participating parties. [1]

Current public trade messages carry trade identity, market, price and size, but their documented schema does not supply that RFQ join. The feed also excludes `KXRFQ` markets from an unfiltered all-markets subscription unless explicitly named. Absence of a captured print is therefore not automatically evidence of non-execution. [2] Historical records need the source semantics applicable to those records; today's documentation cannot silently rewrite them.

For other cases the exact output is a compatible set

\[
\mathcal Z(o)=\{z:O(z)=o\},\qquad
F(o)\in[\inf_{z\in\mathcal Z(o)}F(z),\sup_{z\in\mathcal Z(o)}F(z)].
\]

A conditional fill probability additionally needs an observation model. Cross-channel correlations can become predictive features in that model, validated against identified executions; they are not truth labels merely because they look persuasive.

### 4.2 Why a public-tape cancel simulation is conditional

Suppose a hypothetical quote is between one unit ahead and one unit behind it. The public tape reports cancellation of one unit followed by a one-unit trade. Cancelling the ahead unit lets the trade fill the hypothetical quote; cancelling the behind unit leaves the ahead unit to absorb the trade. Both hidden queues give the same aggregate depth changes and prints. Their hypothetical fills differ.

Thus even a fixed-tape replay cannot recover an exact queue counterfactual from aggregate L2 alone. An exact simulation is possible *within* a specified model supplying queue identities or their conditional law, matching rules, latency, hidden liquidity and the market's response to the hypothetical action. Treating the future tape as unaffected is itself a causal assumption.

Under such a model, define the effect as the difference between the two fully accounted policy outcomes on the same modeled exogenous history: cancel versus remain. It includes toxic fills avoided, profitable fills forfeited, lost priority, re-entry costs and later inventory consequences. It has no universal positive sign: avoiding a fill with net value -1 helps by 1; avoiding one with value +1 hurts by 1. A post-shock markout alone proves neither quantity.

### 4.3 Inventory can improve price and risk simultaneously

Let W(ω)>0 be terminal wealth before a prospective trade, and X its payoff. In a finite outcome model, define the total indifference payment c(ε) by

\[
E_P\log(W+\epsilon X-c(\epsilon))=E_P\log W,
\qquad c(0)=0.
\]

For sufficiently small ε, positivity and differentiation hold. The derivative with respect to c is `-E[1/W]<0`, so the implicit function theorem applies. Differentiating at zero gives

\[
c'(0)=\frac{E_P[X/W]}{E_P[1/W]}=E_{Q^W}[X],\qquad
\frac{dQ^W}{dP}=\frac{1/W}{E_P[1/W]}.
\tag{2}
\]

The density is positive P-almost surely and integrates to one. Accordingly, marginal prices at the **same inventory state** are linear, price a unit cash payoff at one, and respect payoff dominance. This is a rigorous coherence result. It does not price finite simultaneous quotes at unchanged inventory, provide depth, or remove Γ states that P assigns zero probability.

For a concrete benefit, take two equally likely states, W=(1,3), and a zero-cost hedge X=(1,-1). Wealth becomes (2,2), and the exact expected log improvement is

\[
\log2-\tfrac12\log3=\log(2/\sqrt3)>0.
\]

The marginal willingness to pay from (2) is .5; the full-unit indifference payment is `2-√3`, demonstrating why finite quotes need the actual nonlinear calculation. A dealer with this inventory can rationally value the hedge more than a dealer with flat wealth. Profitability still depends on attainable execution costs.

For losses with finite suprema on nonempty Γ define `R(L)=sup_{ω∈Γ}L(ω)`. Since `L(ω)+x(ω)≤R(L)+R(x)` for every world,

\[
R(L+x)\le R(L)+R(x),\qquad
R(L+x)-R(L)\le R(x).
\tag{3}
\]

The increment can be negative: L=(2,0), x=(-1,0) reduces R from 2 to 1. The nonnegative reserve `max(0,R)` is also subadditive. Actual custody release additionally requires legally effective netting in the relevant pools, currency and timing, and safe execution prefixes. A terminal hedge across unconnected venues does not authorize immediate collateral release.

These facts establish the inventory benefit. They do not establish an RFQ-trilemma impossibility result or its defeat. ParlayMarket §4.1.2 presents three descriptive design tradeoffs involving liquidity consistency, information aggregation and bounded loss, not a quantified universal theorem there. Our conclusions are (2), (3) and funded execution, without borrowing a stronger impossibility claim from that discussion. [3]

### 4.4 Information-directed sampling with censored observations

Assume a specified Bayesian model, a finite-entropy latent optimal comparator A*, and well-defined expected rewards and conditional observations. At history Hₜ choose an action distribution πₜ. Let Δₜ be nonnegative conditional expected regret, gₜ the conditional mutual information about A* in the next action/observation pair, and Γₜ=Δₜ²/gₜ, taking Γₜ=0 when both are zero. If gₜ=0<Δₜ, no finite information-ratio bound is available. For finite displayed expectations,

\[
E\sum_{t\le T}\Delta_t
=E\sum_{t\le T}\sqrt{\Gamma_tg_t}
\le\sqrt{E\sum_{t\le T}\Gamma_t\;E\sum_{t\le T}g_t}
\le\sqrt{E\sum_{t\le T}\Gamma_t\;H(A^*)}.
\tag{4}
\]

The first inequality is Cauchy–Schwarz, first over time and then over histories. The second is the mutual-information chain rule: accumulated information about A* cannot exceed its prior entropy. This is the Russo–Van Roy information-ratio guarantee. [4]

Censoring is allowed if included in the observation likelihood. A non-fill can be informative under a known acceptance mechanism. A deletion with unidentified cause cannot be substituted for that observation. Inventory-dependent continuing control also needs an appropriate comparator and transition model; a stationary bandit theorem does not supply them automatically.

At 4,766 messages per second the arithmetic is **17,157,600 per hour**, not 170,000. More fundamentally, duplicate or uninformative messages can have gₜ=0. Raw rate establishes neither independent sample size, information gain, calibration nor realized return.

### 4.5 Markups and randomized quotes

For a static seller with fixed unit cost c and buyer reservation-price CDF F, expected profit is `(p-c)(1-F(p))`. At an interior differentiable stationary point with density f(p)>0,

\[
1-F(p)-(p-c)f(p)=0
\quad\Longrightarrow\quad
p-c=\frac{1-F(p)}{f(p)}.
\tag{5}
\]

This inverse-hazard formula also needs global-optimum conditions. Under log utility with initial wealth W and deterministic filled-trade profit, the objective becomes `(1-F(p))log(1+(p-c)/W)`. Its stationary condition is instead

\[
\frac{1-F(p)}{f(p)}
=(W+p-c)\log(1+(p-c)/W).
\]

Random payoff, adverse selection, changing cost and continuing inventory further alter the equation. An inverse-hazard markup is not a universal Kelly quote.

Nor does adding random noise prove quote privacy. If repeated quotes are `q_j=m(I)+ε_j` for fixed inventory I and independent mean-zero noise with variance σ², then their average has mean m(I) and variance σ²/N. Chebyshev gives

\[
P(|\bar q-m(I)|\ge d)\le\frac{\sigma^2}{Nd^2}.
\]

An observer learns the inventory-dependent mean increasingly well; if m is invertible, this can identify I. Randomization may slow inference or optimize a specified leakage objective, but offers no absolute protection. Barzykin and coauthors analyze adverse selection and price-reading adjustments; the cited paper does not establish the claimed randomized-dithering guarantee. [5]

## 5. Source-defined payoff differences

### 5.1 The executable dominance theorem

First place two actual cash-flow rights in a justified common currency and payment-time representation. Let `Δ(ω)=C_A(ω)-C_B(ω)` on the source-defined Γ. Buying A and selling B at complete all-in constant cost

\[
c=\operatorname{ask}_A-\operatorname{bid}_B+
\text{fees, borrow and funding costs}
\]

produces net payoff `Π(ω)=Δ(ω)-c`. Therefore

\[
\Pi(\omega)\ge0\ \forall\omega\in\Gamma
\quad\Longleftrightarrow\quad c\le\inf_{\Gamma}\Delta.
\tag{6}
\]

This follows by subtracting c in every world. With state-dependent costs the exact criterion is `inf_Γ(Δ-c(ω))≥0`; replacing costs by a certified upper bound gives a sufficient condition. Separate prefix funding is still required.

Thus Δ≥0 is useful, but approximately equal quoted prices do not establish a free option. Even at identical purchase/sale prices, two .01 fees give c=.02; any world with Δ=0 loses .02. Midpoints further omit executable spreads. The correct structural term is *pathwise payoff dominance*; it is stronger than an assertion about marginal stochastic dominance without a common coupling.

If Π≥0 and a specified law gives positive probability to Π>0, expected log growth from a positive funded bankroll is strictly positive, subject to integrability. Uniform positive growth across K needs quantitative mass and payoff bounds: for example, if every P∈K assigns at least ε to `Π≥d>0`, then

\[
\inf_{P\in K}E_P\log(1+\Pi/W)
\ge\epsilon\log(1+d/W)>0.
\]

Repeatability and capital-recovery time require additional execution and funding evidence.

### 5.2 A corridor is not every difference of definitions

For thresholds K₁<K₂ on the *same* terminal variable,

\[
1\{X>K_1\}-1\{X>K_2\}=1\{K_1<X\le K_2\}.
\tag{7}
\]

This is a digital corridor. It is not generally a convex function: two points outside opposite ends have value zero while an interior midpoint has value one, violating convexity. “Optionality” and “positive convexity” are different statements.

For different dates,

\[
1\{X_{T_1}>K\}-1\{X_{T_2}>K\}
\]

takes +1 when the first observation is above and the second below, and -1 on the reverse path. No dominance follows without source-backed nesting or restrictions on the paths. Meeting-day versus effective-day, differing averages, rounding and fallback clauses must be evaluated by their actual definitions. Sharing an underlying coordinate does not make their native cash rights or payment times identical.

Under a specified common-maturity pricing law with CDF F and deterministic discount factor d, (7) has value `d(F(K₂)-F(K₁))`. This is a valid calculation, not a guarantee of a closed-form CDF. Different continuous or jump laws give different probabilities; a declaration of the model class does not determine them. General models may require numerical integration with certified error. A joint path law is also needed for intermediate cash and risk, even when the expectation of a payoff difference can be computed from two marginal probabilities.

### 5.3 What generalizes to other contracts

A reusable payoff compiler can extend compositionally. Suppose each primitive source clause has a proved equality between its native cash-flow semantics and its compiled expression, and every composition operator preserves that equality. Structural induction on the contract expression then proves equality for the whole compiled contract: apply the primitive theorem at a leaf, and the preservation theorem to the induction hypotheses at each composite node.

That is the generalization theorem. Its premises include each new mechanism's source authority, elections, notices, discretionary clauses, dates, currency, priority and enforceable payment rules. M&A covenants, convertible resets and CDS definitions can reuse arithmetic and logical operators while requiring new native semantic proofs. A clause-expression identity supplies neither venue depth nor capacity at $10 million or $1 billion. Those scale claims need executable liquidity, financing and observed performance.

## Primary sources

1. Kalshi Communications: <https://docs.kalshi.com/websockets/communications>. Current access rules, obscured-RFQ reveal behavior and native execution identities. Historical applicability must be separately established.
2. Kalshi Public Trades: <https://docs.kalshi.com/websockets/public-trades>. Public schema and explicit subscription requirement for `KXRFQ` markets.
3. Rana et al., *ParlayMarket*, §4.1.2: <https://arxiv.org/html/2603.22596v1#S4.SS1.SSS2>.
4. Russo and Van Roy, *Learning to Optimize via Information-Directed Sampling*, Proposition 1: <https://arxiv.org/html/1403.5556v7>.
5. Barzykin et al., *Optimal Quoting under Adverse Selection and Price Reading*: <https://arxiv.org/html/2508.20225v1>.

These analytical results do not authorize a live order, identify an unlinked historical fill, or supply a new contract's source semantics.
