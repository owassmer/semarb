# Transaction-cost wealth tests, transfers and fee reserves

This note proves transaction-cost wealth tests and fee-reserve implications with acquisition-value initialization, conservative time-weighted-return normalization for transfers, all-size execution-cost domination, and the full-history maker moment condition. The revised distinction between a fee reserve and a constitutive fee law is correct and is retained throughout.

The finite discrete statements below have a companion Lean file, `CpsWealth.lean`. Continuous-time statements are analytical proofs with explicit stochastic-calculus assumptions; they are not claimed to have been formalized in that file. A probability model is a premise of a statistical guarantee, not something established by a numerical calculation on one tape.

## 1. A finite discrete CPS e-process

### 1.1 Setup and precise null

Fix a common cash numeraire and measure all quantities in its discounted units. If currencies differ, a valid conversion and cash-flow model is required; native dollars, USDC, collateral claims and unreleased settlement proceeds cannot simply be summed as cash. At any finite horizon, assume finitely many positions and decision events, or impose the integrability and summability conditions needed for the same operations on infinite sums.

Let `F_t` contain every signal available to the policy, including quote observations, fills, private order outcomes, revisions, funding state and its randomization. For each physical null law `P`, assume there is an adapted integrable shadow-price vector `S^P_t` such that

\[
\mathbb E_P[S^P_{t+1}\mid\mathcal F_t]=S^P_t.
\tag{1}
\]

Prices must be interpreted consistently with dividends and settlement. One may use cum-dividend price processes, or ex-dividend prices with the corresponding cash credits and extinguished positions. Crediting a settlement to cash while retaining the same payoff in inventory counts it twice.

There are two useful execution premises. For immediately executed complete acts, let `C_exec` be their signed total cash outlay, including fees, rebates that are actually earned under the source terms, and every component of the act. Require

\[
(S^P_t)^\top\Delta q_t\le C_{\rm exec,t}
\tag{2}
\]

for every act and size allowed by the null and policy. Equivalently, the trade's shadow-wealth increment is nonpositive. For a stochastic maker or RFQ fill, the weaker conditional premise in §1.5 suffices.

Write shadow wealth as

\[
X^P_t=C_t+q_t^\top S^P_t.
\]

The policy is nonanticipating: `q_t` is chosen with `F_t` and is the inventory exposed to the next price move. Require nonnegative shadow wealth at every intermediate event, and integrability of the finite conditional calculations. A sufficient observable condition is a nonnegative conservative lower mark `L_t` satisfying

\[
0\le L_t\le X^P_t\le A_t,
\tag{3}
\]

where `A_t` is an acquisition upper mark. These bounds must hold for every null law, using source-grounded marks and feasible depth. A mark for a halted residual based on its worst Γ payoff can be a lower *valuation* bound; that does not make the amount immediately withdrawable cash.

Initially choose a positive denominator `K_0` with

\[
X^P_0\le K_0\quad\text{for every null }P.
\tag{4}
\]

Starting with cash alone makes `K_0=C_0` sufficient. With pre-existing inventory, the revised choice `K_0=A_0` is sufficient when `A_0>0`; using its bid liquidation value is generally not sufficient. For now suppose no external deposits or withdrawals. Section 1.4 supplies the revised normalization when these occur.

The physical null is the collection of laws satisfying these premises. A classical consistent price system often consists of a shadow price and an *equivalent pricing measure Q*. That alone does not establish a statistical guarantee under the physical law P. Schachermayer's Proposition 1.6 explicitly places the supermartingale property under Q, the measure of the consistent price system. This distinction is essential, not a naming choice. [1]

### 1.2 Derivation of the wealth inequality

At a complete execution, cash changes by `-C_exec` and inventory by `Δq`. Thus

\[
\Delta_{\rm trade}X^P
=-C_{\rm exec}+(S^P)^\top\Delta q\le0.
\tag{5}
\]

For separate purchases and sales this follows from all-volume conditions

\[
A_i(u)\ge uS^P_i,\qquad B_i(v)\le vS^P_i,
\quad u,v\ge0,
\]

and nonnegative additional ticket fees. Nonconvexity does not obstruct this implication. What matters is the inequality for the complete actual cost, with each fee counted once. An effective one-unit touch that includes a fixed fee is not automatically an all-volume bound.

For the liquidation bound, write `q_i=q_i^+-q_i^-`. Then

\[
B_i(q_i^+)-A_i(q_i^-)
\le q_i^+ S^P_i-q_i^-S^P_i=q_iS^P_i.
\]

Summing proves the lower half of (3). Reversing the acquisition and disposal sides proves

\[
C_t+q_t^\top S^P_t
\le C_t+\sum_i\{A_i(q_i^+)-B_i(q_i^-)\}=A_t.
\tag{6}
\]

These sums require compatible simultaneous executions, or otherwise conservative source-certified bounds. Two representations of the same shared order-book resource cannot both supply independent liquidation depth.

Between executions,

\[
\mathbb E_P[q_t^\top(S^P_{t+1}-S^P_t)\mid\mathcal F_t]=0,
\]

because `q_t` is measurable with respect to `F_t`. Adding the next nonpositive execution increment gives

\[
\mathbb E_P[X^P_{t+1}\mid\mathcal F_t]\le X^P_t.
\tag{7}
\]

No independence between instruments, maturities, fills or observations was used. Overlapping positions and mid-life exits are permitted. Their accounting, funding and conditional-price premises still have to hold.

There is a direct connection to a Γ solvency proof. If the source-defined conditional payoff worlds satisfy `C_t+q_t·Y(ω)≥0` for every `ω∈Γ_t`, the physical conditional law is supported on those worlds, and `S^P_t=E_P[Y|F_t]`, then

\[
X^P_t=\mathbb E_P[C_t+q_t^\top Y\mid\mathcal F_t]\ge0.
\]

The companion file proves this finite conditional-sum implication. It proves nonnegative shadow value, not immediate liquidity or a positive bid liquidation mark. Those remain distinct source/funding statements.

### 1.3 E-process and crossing theorem

Set

\[
E_t=\frac{L_t}{K_0},\qquad M^P_t=\frac{X^P_t}{K_0}.
\]

Then `M^P` is a nonnegative P-supermartingale, `M^P_0≤1`, and `0≤E_t≤M^P_t`. For every finite stopping time `τ`,

\[
\mathbb E_P[E_\tau]\le\mathbb E_P[M^P_\tau]\le1.
\tag{8}
\]

This is the e-process property. The observed process itself need not be a supermartingale; domination by a law-specific nonnegative supermartingale is enough. Such a distinction is already part of the e-process literature. [2, 3]

Here is a finite proof of the stopping statement without assuming optional stopping as an unexplained step. At a terminal node, the observed value is at most its shadow value. At a node where the stopping rule stops, the same inequality applies. At a node where it continues, induction bounds each child's expected stopped value by that child's shadow value. Multiplication by the nonnegative conditional probabilities, summation and (7) bound the result by the parent's shadow value. Induction to the root proves (8).

Let `τ_n` be the first event up to `n` at which `E_t≥1/α`, stopping at `n` if no such event occurs. Nonnegativity and (8) imply

\[
\frac1\alpha P\!\left(\max_{t\le n}E_t\ge\frac1\alpha\right)
\le\mathbb E_P[E_{\tau_n}]\le1.
\]

Hence

\[
P\!\left(\exists t\le n:E_t\ge\alpha^{-1}\right)\le\alpha.
\tag{9}
\]

For countably infinite discrete time, continuity of probability for increasing events extends (9) to all finite event times. Fatou's lemma extends (8) to almost-surely finite stopping times; a value at an infinite stopping time needs an explicitly defined limit or liminf convention. There is no unrestricted undefined `E_∞` in the theorem.

The companion Lean file proves the finite optional-stopping and crossing results for a tree carrying both the observable mark and its shadow dominator. It also derives the one-step shadow bound from finite conditional martingale pricing and complete execution-cost domination. Thus the probabilistic tree premise is connected to the financial inequalities rather than merely renamed.

### 1.4 Revised conservative time-weighted normalization

Now let `K` change only at explicitly sequenced external cash transfers, with trades and market moves represented separately. Just before a transfer write `L≤X≤A`, `K>0`. The transfer changes shadow wealth by the actual net cash amount `d`, leaving inventory unchanged. All quantities are in the same numeraire.

For a deposit `d≥0`, require `L>0` and set

\[
K'=K\frac{L+d}{L}.
\]

The exact ratio comparison is

\[
\frac{X+d}{K'}\le\frac XK
\iff L(X+d)\le X(L+d)
\iff dL\le dX.
\tag{10}
\]

The last inequality follows from `L≤X`. The new denominator is positive. A deposit therefore cannot increase the normalized shadow evidence.

For a withdrawal `u=-d≥0`, require both

\[
u<A\quad\text{and}\quad u\le X,
\]

and set

\[
K'=K\frac{A-u}{A}.
\]

Then `K'>0`, `X-u≥0`, and

\[
\frac{X-u}{K'}\le\frac XK
\iff A(X-u)\le X(A-u)
\iff uX\le uA.
\tag{11}
\]

This follows from `X≤A`. The *separate* condition `u≤X` preserves solvency. An observable sufficient condition is `u≤L`, or a stronger Γ-certified post-transfer solvency proof. `u<A` by itself does not preserve nonnegative wealth: `X=1/2`, `A=1`, `u=3/4` leaves negative shadow wealth despite a positive denominator.

Between flows, the previous positive `K` is known at the parent information state, so

\[
\mathbb E_P[X_{t+1}/K_t\mid\mathcal F_t]
\le X_t/K_t.
\]

At the subsequent flow, (10) or (11) decreases the ratio pathwise. Their composition makes `X_t/K_t` a nonnegative supermartingale on the enlarged event sequence. Since `L_t/K_t≤X_t/K_t`, the same e-process and Ville guarantees hold. K may depend on the observed history; it need not be independent. In finite discrete time, positivity and the stated finite conditional expectations are enough; bounded K alone is neither the essential condition nor a substitute for a denominator bounded away from zero when that is needed for continuous localization.

The boundary cases are part of the contract:

* A deposit with `L=0` does not use this division. A different positive certified lower mark can be used if one exists. Otherwise preserve the old test by stopping it and account for new capital under a separately initialized test and explicit error-budget rule. There is no justified epsilon clamp.
* A withdrawal with `u=A` gives `K'=0`. Stop the test before that transfer; do not evaluate `0/0` or restart its accumulated evidence as though nothing happened. A full withdrawal at `A=X=L` is an ordinary instance of this case.
* Flows occur at stopping times and use the correct pre-transfer marks. Collapsing a trade, its fee and a capital transfer into one net change can obscure the inequalities being proved.
* A transfer between two included custody accounts is internal to the aggregate portfolio. It does not become fresh external capital because its cash changes venue. Trade proceeds, settlement payments and rebates are also returns or constitutive cash flows, not external contributions. Transfer costs and temporarily unavailable funds still belong in the execution/funding state.

The Lean file proves (10), (11), positivity, the withdrawal-solvency distinction and finite conditional composition with a history-dependent denominator.

### 1.5 Revised maker and RFQ condition

Let a complete posted action be selected at `F_t`. Its next fill is the random signed vector `D`, its signed total cash outlay is `C_exec`, and the price after observing the fill is `S_{t+1}`. Inventory becomes `q_t+D`, so

\[
X_{t+1}-X_t
=q_t^\top(S_{t+1}-S_t)
 +D^\top S_{t+1}-C_{\rm exec}.
\tag{12}
\]

Consequently the revised premise

\[
\mathbb E_P[D^\top S_{t+1}-C_{\rm exec}\mid\mathcal F_t]\le0
\tag{13}
\]

and the martingale property imply (7). This is the correct whole-fill moment. It includes size, side, the no-fill branch, fees, rebates and fill/price covariance, conditioned on all information used to choose the quote. It does not assume a fill is exogenous or informative only through a later settlement.

An average unit surplus over all filled trades is weaker. Consider two equally likely histories known before quoting, unit surplus `+1` in the first and `-1` in the second, with every order filled. Their average unit surplus is zero. Starting from capital 1, buy two units at price 0 of a claim paying 1 in the first history; buy half a unit at price 2 of that same payoff in the second. Final wealth is 3 or 1/2, each with probability 1/2. Expected normalized wealth is 7/4, not at most 1. The policy used the known history to change size, which the unconditioned unit test discarded. Equation (13) detects this immediately.

### 1.6 What this proves about calibration of K

The theorem is an anytime-valid test of the specified physical no-edge null. It is not, by itself, calibration of an arbitrary settlement forecast or a source of hard solvency.

For a full-path hypothesis `P_h`, one can construct `S^h_t=E_{P_h}[Y|F_t]` and use the theorem only after establishing all its cost, filtration, cash-flow and admissibility premises under `P_h`. If an `h`-specific observable process and normalization satisfy them, then inversion of its e-process is valid for that hypothesis. The unobserved dominators may differ by h. For a parameter-indexed confidence set, pointwise validity for the true parameter supplies its coverage; claims about simultaneous rejection of multiple true nulls or an adaptively selected collection require the corresponding multiple-testing construction.

But many useful forecast laws intentionally predict positive edge against executable prices. A law assigning probability .9 to a binary payoff offered at .5 does not satisfy a physical CPS no-edge condition for buying it. That failure of the premise is not evidence that the forecast is false. The common observed trading-wealth process tests the no-edge class; it cannot be relabeled as a general calibration process for all such forecast laws.

To grade overlapping forecasts directly, supply a full conditional observation/fill/settlement model, or a valid prequential factor or likelihood-ratio process whose next conditional mean is at most one after *all* information already revealed. Reusing a future outcome across overlapping factors without updating those conditional laws can double-count the same evidence. The overlapping escrowed tests in `settlement/calibration.rs` still require their own conditional validity argument; the CPS theorem does not supply it. A terminal native-outcome distribution alone supplies neither the intermediate quote/fill process nor those conditional transitions.

All Γ funding and custody obligations remain pathwise. Rejecting a physical null or retaining a K hypothesis does not remove a zero-probability Γ world, release collateral early, or establish source identity.

### 1.7 Assumptions that cannot be dropped

Acquisition normalization and complete execution costs repair the initial-mark, total-cost and maker issues. The following counterexamples explain why those repairs and the remaining assumptions matter.

1. **Pricing measure versus physical law.** A binary payoff has physical success probability .9 and frictionless price .5. A pricing measure Q with success probability .5 exists. Buying two units from cash 1 gives wealth 2 with physical probability .9, so the level-1/2 crossing probability is .9, not ≤.5. Classical no-arbitrage under Q does not give a P-valid e-process.
2. **Initial bid normalization.** One already-owned YES unit, no cash, physical conditional value .5, bid .01 and ask .5 can see its bid rise to .5 without any change in physical conditional value. Dividing by the initial bid reports a deterministic 50-fold rise. Dividing by initial acquisition mark .5 gives at most one. With terminal Bernoulli(.5) and initial bid .4, the expected terminal ratio under bid normalization is .5/.4=1.25.
3. **Midpoint marking.** Buy one unit for .52 with capital .52 when the shadow price is .50. Keep the bid at .48 and raise the ask from .52 to .58. The midpoint becomes .53, exceeding starting capital deterministically although the shadow price stays .50. A midpoint wealth ratio is not dominated by shadow wealth.
4. **Domination is not a supermartingale property of L.** A constant shadow value 1 can dominate an executable lower mark that rises deterministically from .6 to .8 when a spread narrows. This lower mark has positive conditional drift, but its normalized value is still an e-process dominated by 1.
5. **Effective touch is not an all-size price.** Let purchase cost be `.5q+.5` for any positive q, from a fixed ticket fee. The one-unit effective ask is 1, but two units cost 1.5. A constant terminal payoff and shadow price 1 satisfy that effective one-unit touch, yet the two-unit purchase earns .5 with certainty. The all-size inequality in (2) excludes the example. Raw ordered book levels plus separately counted nonnegative fees are a sufficient construction of (2).
6. **Filtration.** If a signal revealing the binary payoff is already available to the trader, the constant .5 conditional price is not a martingale in that enlarged filtration. Buying only after a known Yes cannot be certified by omitting the signal from the null's conditioning information.
7. **Admissibility.** Fair-coin doubling bets 1,2,4,... until the first win have net profit 1 almost surely at their stopping time, while interim losses and credit needs are unbounded. The stopped payoff does not contradict optional stopping; the missing lower-bound/integrability hypotheses explain it. A terminal-only Γ payoff statement cannot replace prefix solvency. Even a constant-payoff long/short hedge can be terminally solvent while its immediate bid/ask liquidation value is negative.

When a lower mark can be negative but nonnegative shadow wealth is separately proved, `max(L,0)/K` is still dominated and yields a valid statistical process. That clipping does not repair a trading-solvency violation or make cash available.

### 1.8 Continuous-time extension

A sufficient continuous version is as follows. Work on a filtered probability space with the usual conditions. Let the shadow gain process be a càdlàg local martingale under the physical null law. Let holdings be predictable and integrable for that process. Require the complete self-financing accounting identity, including settlement, fees and execution jumps, to give

\[
X_t=X_0+\int_0^t q_{s-}^{\top}\,dS_s-D_t,
\]

where D is nondecreasing, or a suitable local-supermartingale compensator replaces pathwise execution loss for stochastic maker fills. Assume X is nonnegative and all portfolios/costs are well defined. Localization makes the martingale integral a true martingale on stopped intervals; conditional Fatou applied to the nonnegative stopped wealth then makes X a supermartingale. An optional nonnegative L dominated by X inherits the stopping bounds. Right-continuity/separability or an optional strong-supermartingale formulation supplies the all-times crossing statement. [1]

For external flows, take positive adapted finite-variation K with locally controlled reciprocal, split transfers from market/trade events, and impose (10)/(11) at each jump. Between jumps, the normalized stochastic integral has predictable integrand `q_{-}/K_{-}`. Continuous deposits dD add drift `(dD/K)(1-X/L)≤0`; continuous withdrawals dU≤0 add drift `(dU/K)(1-X/A)≤0`. Appropriate finite variation and local finiteness/integrability prevent accumulated transfers from making the expression undefined. The resulting nonnegative local supermartingale is a supermartingale by the same localization argument.

“Continuous time” thus requires more than the six-line finite argument. Nor can terminal equality `S_T=Y` for a merely local martingale automatically be replaced by `S_t=E[Y|F_t]`; uniform integrability, true-martingale conditions or direct shadow bounds are needed for that step. Bounded genuine conditional-payoff prices are a useful sufficient case.

### 1.9 A valid risk-premium extension

The original proposed whole-wealth factor `exp(-h²t/2)` is false in general. Let

\[
dW_t/W_t=dt+dB_t,\qquad W_0=1.
\]

The instantaneous Sharpe ratio is 1, and `W_t=exp(B_t+t/2)`. The proposed process is `exp(B_t)`, with expectation `exp(t/2)>1`.

A constructive repair works with power wealth. Suppose, in discounted units,

\[
\frac{dW_t}{W_t}=v_t^\top\theta_t\,dt+v_t^\top dB_t,
\quad\|\theta_t\|\le h_t,
\quad0<\eta<1,
\]

with a positive admissible wealth process and predictable stochastic-integrable exposure. Itô's formula gives drift coefficient

\[
\eta v_t^\top\theta_t-
\frac{\eta(1-\eta)}2\|v_t\|^2
\le \eta h_t\|v_t\|-
\frac{\eta(1-\eta)}2\|v_t\|^2
\le\frac{\eta h_t^2}{2(1-\eta)}.
\]

The last inequality follows by completing the square:

\[
\frac{\eta h^2}{2(1-\eta)}-
\left(\eta hx-\frac{\eta(1-\eta)}2x^2\right)
=\frac{\eta}{2(1-\eta)}((1-\eta)x-h)^2\ge0.
\]

Consequently

\[
\exp\!\left(-\int_0^t\frac{\eta h_s^2}{2(1-\eta)}ds\right)
\left(\frac{W_t}{W_0}\right)^\eta
\tag{14}
\]

is a nonnegative local supermartingale and hence a supermartingale. Nonpositive execution-cost jumps preserve the inequality because the power function is increasing. At a separately modeled execution stage with nonnegative post-execution wealth and `E[W_after|F_before]≤W_before`, conditional Jensen gives the same conclusion for power wealth. At `η=1/2`, the original penalty works on **square-root wealth**, not wealth itself. General jumps require their own compensator and integrability bounds; the Brownian formula is not a theorem about arbitrary jump markets.

With the revised TWR denominator, the same reasoning applies to normalized shadow wealth `X/K` starting at most one, provided its between-flow dynamics satisfy the diffusion premises and the transfer updates add only the proved nonpositive drift. The observable process with `(L/K)^η` in place of `(X/K)^η` is dominated by it and is therefore a valid e-process as well.

Alternatively, if an observable valid stochastic deflator Z is supplied, `ZX` can be a physical-law supermartingale and can dominate `ZL`. A bound on a pricing kernel's Sharpe ratio does not make its realized density equal to a deterministic exponential. Cochrane–Saá-Requejo's good-deal bounds constrain stochastic discount factors and their volatility; they do not establish the discarded deterministic whole-wealth normalization. [4]

### 1.10 Attribution and genuine contribution

Schachermayer's 2013 Proposition 1.6 already proves that admissible self-financing shadow wealth dominates liquidation value and is an optional strong supermartingale under the CPS measure. The 2020–2023 e-process literature supplies the dominated-process/statistical stopping viewpoint. Larsson–Ramdas–Ruf's 2024 paper, revised in 2025, concerns a numeraire e-variable and reverse information projection; it is not itself the missing theorem required to multiply arbitrary market wealth ratios. [1–3, 5]

The finite combination and revised conservative transfer normalization are useful, precisely stated results. The available evidence does not establish a claim of priority or a theorem “strictly past the frontier.” The practical contribution is a source-bound, cash-flow-correct test tied to actual complete acts and their admissibility, with the physical null stated honestly.

## 6. Fee reserves, posting laws and bitemporal evidence

### 6.1 What the existing accumulator theorem proves

`lean/SemArb/World/FeeAccumulator.lean` is explicit: its bounds concern a *specified transition*, independent of a Rust implementation or a particular venue fee formula. Define a trade quantum `τ>0`, cash-balance quantum `β>0`, signed native revenue `v_j` and nonnegative raw fee `f_j`. Write

\[
g_j=\lceil f_j\rceil_\tau,\qquad
a_j=\lfloor v_j-g_j\rfloor_\beta,\qquad
\epsilon_j=v_j-g_j-a_j\in[0,\beta).
\]

With order accumulator `H_0=0`, the specified rebate and transition are

\[
b_j=\min\{\lfloor H_{j-1}+\epsilon_j\rfloor_\beta,
                 \lfloor g_j+\epsilon_j\rfloor_\beta\},
\]
\[
H_j=H_{j-1}+\epsilon_j-b_j,\qquad D_j=-a_j-b_j.
\tag{15}
\]

Here `D_j` is signed cash debit. Let a reference principal debit `d_j` satisfy `d_j∈βZ` and `v_j≥-d_j`, and let `I_n=Σ_{j≤n}(d_j+v_j)≥0` be cumulative principal improvement. Then

\[
H_n\ge0,\qquad H_n-I_n<\beta.
\tag{16}
\]

For completeness, the induction behind (16) has two cases. If the first term attains the minimum in (15), `H_j` is a rounding remainder in `[0,β)`, so subtracting nonnegative `I_j` preserves the upper bound. If the second term attains it, `-d_j-a_j` is on the β grid and is at most `g_j+ε_j=v_j-a_j`. Hence `b_j≥-d_j-a_j`, and

\[
H_j-I_j
\le H_{j-1}-I_{j-1}+\epsilon_j+a_j-v_j
=H_{j-1}-I_{j-1}-g_j<\beta.
\]

Nonnegativity of H follows because the returned rebate never exceeds `H_{j-1}+ε_j`. The base case is `H_0=I_0=0`.

Each step also satisfies the exact identity

\[
D_j=-v_j+g_j+H_j-H_{j-1}.
\]

Summing and subtracting reference principal gives

\[
\sum_{j\le n}D_j-\sum_{j\le n}d_j
=\sum_{j\le n}g_j+H_n-I_n
<\sum_{j\le n}g_j+\beta.
\]

The left side lies on the β grid, so

\[
\sum_{j\le n}D_j
\le\sum_{j\le n}d_j+
\left\lceil\sum_{j\le n}\lceil f_j\rceil_\tau\right\rceil_\beta
\le\sum_{j\le n}(d_j+f_j)+n\tau+\beta.
\tag{17}
\]

This is the claimed rounding reserve, with all premises intact. Applying the same argument to every prefix proves prefix safety. `run_debit_le`, `run_debit_le_with_rounding_slack` and `run_prefix_debit_le` already formalize these statements; the companion file gives the explicit `nτ+β` prefix corollary.

The reference-principal grid assumption matters. With `τ=.001`, `β=.01`, two buys each having revenue `-.001` and raw fee zero produce aligned cash changes `-.01` each. The fee cap returns no rounding rebate, so total debit is `.02`. Choosing off-grid references `.001,.001` would make the asserted bound `.002+.002+.01=.014`, which is false. Without the grid premise, the existing valid fallback is `Σ(d_j+f_j)+n(τ+β)`. The companion Lean file evaluates this exact two-step counterexample against the actual mathematical transition.

This accumulator theorem is also distinct from the PMUS cumulative half-even fee evaluator. `Realization/CumulativeFees.lean` proves prefix bounds for that extracted evaluator, including its literal and empirical modes as arithmetic algorithms. `OrderFeeConservation.lean` connects the **literal** mode to the identified source-bound posting. Proving a numerical bound for both algorithms does not make both of them applicable venue law.

### 6.2 The strongest useful funding statement

For each native cash pool, let C be attested spendable cash, E be already committed cash, and R be a source-certified upper bound on the new complete act's cash consumption plus maintenance requirement at **every admissible execution prefix**. If

\[
E+R\le C,\qquad D_n\le R\quad\text{for every prefix }n,
\]

then

\[
C-E-D_n\ge C-E-R\ge0
\tag{18}
\]

at every such prefix. This is the exact funding consequence. A slow-path proof of (17), together with complete fill/cost/source correspondence, can produce R and its outward-rounded fixed-width envelope. Γ determines the supported paths; probabilities in K do not remove a prefix from this funding proof.

Detection after an out-of-envelope debit cannot prevent the first breach. A principal debit of .98 plus a reserved fee of .02 fits cash 1; an actual fee of .03 leaves cash -.01 before any subsequent halt. Thus “halt if outside the envelope” is an important monitoring action but not a proof that arbitrary exchange bugs cannot exceed a reserve. Safety requires a valid actual-debit bound, enforced execution limits, or an explicitly bounded additional risk assumption.

### 6.3 Cash equality, reserves and lawful posting are separate claims

The fee-law distinction is exact: a conservative upper fee bound supports custody safety and does **not** discharge the three unexplained cents.

Let `F_v(x,h)` be the set of charges authorized by the applicable source version v, occurrence x and native order history h. Suppose a theorem establishes

\[
F_v(x,h)\subseteq[\underline f(x,h),\overline f(x,h)].
\tag{19}
\]

Then an authorized charge is within the envelope. The reverse implication does not follow. An exact law charging `.08` has singleton authorized set `{.08}`; a `.09` charge may fit a funding bound of `.10` while still contradicting that law. Even an authorized set `{.08,.10}` has an interval hull containing an unauthorized `.09`. A source rule that itself authorizes every amount in an interval is a different constitutive relation, and still needs its scope, grid, authority and effective date proved.

The source-bound mechanism should preserve three independently meaningful results:

* **Observed cash reconciliation:** opening cash plus the complete identified keeper postings equals the keeper's ending balance exactly.
* **Reserve coverage:** the observed debit or every possible future debit under the certified model is within the funding envelope.
* **Posting-term conformity:** the particular keeper posting belongs to the source-authorized relation for its actual occurrence and history.

The first two cannot manufacture the third. In the existing PMUS case, the retained published rule permits reducing a fill charge to meet the cumulative cap and expressly does not permit increasing its individually rounded charge; the current primary page retains the same rule. [7] The retained two-fill control is two fills of 5 at .61: under the declared API rate, each raw fee is `.0695×5×.61×.39=.08267025`, so the literal charges are `.08,.08`, whereas the keeper reports `.08,.09`. A reserve covering `.17` preserves a useful safety fact and leaves the second posting's `.01` law discrepancy intact. Historical API entry provenance is also a separate applicability obligation; numerical fit cannot supply it.

For a rebate law explicitly based on fees actually paid, a correctly computed rebate can be consistent with its own rule while an underlying gross fee remains disputed. The rebate's source-defined base must be established; this does not validate the disputed base charge's governing law.

An auditable discrepancy record therefore preserves the source version and declared scope, native ordered fills, actual posting and cumulative totals, literal expected charge, exact residual, and reserve comparison. It does not overwrite the applicable law with an empirically fitted mode. The current source-bound exact checker already follows this distinction.

### 6.4 Bitemporal revision theorem

A useful observation record distinguishes at least:

* an immutable raw occurrence locator, including tape identity, receipt sequence and local ordinal;
* the issuer's entity ID, source revision ID or sequence, and retained body digest;
* valid/event time, when the asserted fact applies in the modeled world;
* receipt/transaction time and usability cut, when the desk could know and use it;
* explicit supersession or conflict semantics, when supplied by that source.

A source sequence is not automatically a valid time or a revision number. Its declared semantics decide that. Including an ordinal prevents two different raw entries in one receipt from aliasing; it does not decide whether the entries are duplicates, corrections, separate plays or conflicting reports.

Let `R` be an append-only record list. At evidence cut k, define the decision view only from records with receipt sequence `<k`, further filtered by their availability and validity semantics. If a later list `U` is appended and `k≤|R|`, then

\[
(R\mathbin{++}U).\operatorname{take}(k)=R.\operatorname{take}(k).
\]

Applying the same deterministic view compiler proves that no later revision changes the *as-of-k* view or its decision. A later receipt may change the current assessment of an earlier valid-time event; it may not retroactively enter the original decision's information. The companion Lean file proves this prefix-extension identity for every deterministic reader. The existing `World/Evidence.lean` also distinguishes record receipt, availability and authenticated prefix cuts.

For current filtering, a source-backed revision relation determines which assertions supersede which. Without such a relation, retaining competing assertions is more accurate than silently choosing the last array entry or treating its sequence as an event timestamp. The current Kalshi decoder already includes receipt-local play ordinals and separately retains provider sequence and `first_seen` clock metadata; its retained-data control distinguishes sequence 52/home score 41 from sequence 50/home score 47 under the same play ID.

Treating revisions as noisy observations of a latent state is possible, but requires a conditional observation model. Identity preservation alone supplies no such likelihood. With null `Y~Bernoulli(.5)`, the factor `e=2·1{Y=1}` has expectation 1. Multiplying the same reported fact twice produces `e²=4·1{Y=1}`, whose expectation is 2. A deterministic duplicate has conditional probability one under both models once the first report is known, so its correct additional likelihood ratio is one. Corrections require their joint conditional likelihood rather than a second independent settlement.

The bitemporal distinction is established temporal-database theory; Jensen and Snodgrass formalized valid time and transaction time well before the current system. The contribution here is faithful binding to the tape, source revision semantics and the statistical filtration, not a newly invented notion of two clocks. [6]

## Primary references

1. Walter Schachermayer, *Admissible Trading Strategies under Transaction Costs* (2013; revised 2014), Definition 1.3 and Proposition 1.6. Author manuscript: <https://www.mat.univie.ac.at/~schachermayer/pubs/preprnts/prpr0158.pdf>. Explicitly proves shadow-value domination and optional strong-supermartingale behavior under the CPS measure.
2. Aaditya Ramdas, Johannes Ruf, Martin Larsson and Wouter Koolen, *Admissible anytime-valid sequential inference must rely on nonnegative martingales* (2020 preprint), <https://arxiv.org/abs/2009.03167>.
3. Ramdas, Ruf, Larsson and Koolen, *Testing exchangeability: fork-convexity, supermartingales, and e-processes* (2021 preprint), <https://arxiv.org/abs/2102.00630>; Ruf, Larsson, Koolen and Ramdas, *A composite generalization of Ville's martingale theorem using e-processes*, Electronic Journal of Probability 28 (2023), <https://doi.org/10.1214/23-EJP1019>.
4. John H. Cochrane and Jesús Saá-Requejo, *Beyond Arbitrage: Good-Deal Asset Price Bounds in Incomplete Markets*, Journal of Political Economy 108(1) (2000). Author page: <https://www.johnhcochrane.com/research-all/beyond-arbitrage-good-deal-asset-price-bounds-in-incomplete-markets>. The diffusion repair (14) is derived in this note rather than attributed to a theorem that the paper does not state.
5. Martin Larsson, Aaditya Ramdas and Johannes Ruf, *The numeraire e-variable and reverse information projection*, submitted 2024, revision February 3, 2025, <https://arxiv.org/abs/2402.18810>.
6. Christian S. Jensen and Richard T. Snodgrass, *Semantics of Time-Varying Information* (1996), author manuscript <https://www2.cs.arizona.edu/~rts/pubs/ISJune96.pdf>.
7. Polymarket US, *Fee Schedule*, standard fee rules, <https://docs.polymarket.us/fees.md>. Historical numerical applications use the retained source version in `rows/evidence/sources/22d3a860283f380ea19e05c18ffacf7b86c16de828280138f355d01abc92010c.md`, rather than silently replacing it with today's page.

## Machine-checked scope and validation

The companion module `CpsWealth.lean` contains finite-tree optional stopping and Ville bounds; complete-act and liquidation/acquisition inequalities; conditional market/maker steps; conservative TWR transfer proofs; adaptive denominator composition; the existing accumulator's prefix reserve corollary; a direct off-grid counterexample; fee-law, initial-mark, physical-measure and repeated-observation counterexamples; and as-of-prefix invariance.

Its general power-wealth and square-root drift lemmas verify the scalar completed-square inequalities. It also proves the finite Γ-payoff-solvency implication for shadow wealth. It does not claim a Lean stochastic-calculus proof, a producer proof that actual quotes/fills obey the stated null, or a source-authority proof for an arbitrary fee interval. These distinctions are part of the theorem statements, not unfinished arithmetic.

The module is imported by `lean/SemArb.lean` and included in the complete filesystem and axiom audit. The numerical statements are checked independently of any live execution.
