# Factor laws, exact robust valuation, and transition-law transfer

This note proves factor-law normalization, robust valuation certificates, transition-law transfer and digital-transport bounds. The normalization, convex duality, coverage-transfer, and digital calculations are valid with the premises stated below. Latent dimension alone does not establish a parameter count, inference complexity, absence of overfitting, or a statistical speedup. A robust objective does not replace the native cash and commitment constraints for every admissible execution prefix.

All logarithms are natural. Total variation is `TV(P,Q) = (1/2)||P-Q||_1`. The Wasserstein radius below is a *transport-cost budget*. If the chosen distance is `W_p` with radius `r` and ground cost `d^p`, that budget is `r^p`.

The accompanying `lean/SemArb/FactorCertificates.lean` is included in the complete Lean audit. It formalizes the finite certificate implications, not the empirical claim that an inferred state or transition family describes the world. Its theorem statements distinguish numerical certificates from source and model correspondence.

## 1. A factor law needs a partition function and a declared latent marginal

Let `Y` be a finite set, let `μ` be a probability law on a latent space `X`, and let `p(y|x)` be a nonnegative conditional probability mass function. Define

\[
q_0(y)=\int p(y\mid x)\,\mu(dx),\qquad
g(y)=\mathbf1_\Gamma(y)\prod_c\psi_c(y_c),\qquad
Z=\sum_y g(y)q_0(y).
\]

Assume that every factor is nonnegative and `0 < Z < ∞`. Then

\[
q(y)=Z^{-1}g(y)q_0(y)
\]

is a probability law supported on `Γ`. This follows by summing: every term is nonnegative and their sum is `Z/Z=1`; an excluded world has a zero hard factor. Exact equality of support with `Γ` needs `g(y)q_0(y)>0` for every `y∈Γ`. A hard constraint cannot repair a base model which already assigns zero probability to a possible world.

The joint interpretation carries an additional consequence. Put

\[
z(x)=\sum_y g(y)p(y\mid x).
\]

The globally normalized joint law is

\[
Q(dx,y)=Z^{-1}g(y)p(y\mid x)\mu(dx).
\]

Its latent marginal is `μ_g(dx)=z(x)μ(dx)/Z`, and its conditional law of `Y` given `x` is `g(y)p(y|x)/z(x)` wherever `z(x)>0`. Global conditioning has reweighted the latent states. Keeping the original `μ` and normalizing each conditional law locally instead gives

\[
\widetilde q(y)=\int\frac{g(y)p(y\mid x)}{z(x)}\,\mu(dx),
\]

which is a different construction. These agree when `z(x)` is constant almost surely; they do not agree in general.

For example, let `X=0,1` each have probability `1/2`, let outcomes be `a,b,c`, and use conditional laws `(0.8,0.1,0.1)` and `(0.1,0.1,0.8)`. Condition on `Γ={a,b}`. Global normalization gives `q(a)=9/11`; local normalization followed by the original mixture gives `q̃(a)=25/36`. The globally conditioned latent probability of `X=0` is `9/11`, rather than `1/2`.

Hard conditioning can also destroy conditional independence. Two fair independent bits conditioned on equality have probabilities `P(00)=P(11)=1/2`. Their individual marginals remain fair, but `P(11)=1/2≠1/4`. An independent-Bernoulli cardinality recurrence therefore needs to be justified *after* the governing hard constraints, or embedded in a valid factor elimination scheme.

### What controls exact inference

For finite variables with at most `q` states, ordinary variable elimination with induced width `w` uses tables of at most `q^(w+1)` entries. With an elimination order and `O(N)` factor operations, its arithmetic cost is `O(N q^(w+1))`, up to factor-evaluation and table-construction costs. Evaluating at `S` latent quadrature nodes multiplies that cost by `S`; the error of replacing the continuous latent law by those nodes is a separate obligation. Certain high-arity factors have special recurrences, but their presence does not make an arbitrary factor graph tractable.

There is a direct obstruction to a universal polynomial claim. Give `N` Boolean variables the uniform base law, and let each hard factor indicate that a three-literal clause is satisfied. Then `Z=#SAT/2^N`; even deciding whether `Z>0` decides satisfiability. A sparse list of small factors does not, by itself, bound treewidth or remove this obstruction. The certificate should carry a checked elimination/decomposition structure or accept a conservative alternative when exact elimination is expensive.

A low-dimensional latent variable also does not imply `O(r)` learned parameters. A logistic factor model `p_i(x)=σ(a_i+b_i^T x)` already has `N(r+1)` loading parameters before describing the latent law. More decisively, one real latent variable can encode any finite joint distribution: divide `[0,1]` into intervals of the desired masses and deterministically decode each interval to an outcome vector. That construction is expressive, but the interval boundaries and decoder contain the complexity.

The actual ParlayMarket paper is identifiable: Rana, Nadkarni, Moshrefi, and Viswanath, *ParlayMarket: Automated Market Making for Parlay-style Joint Contracts*, AFT 2026, DOI `10.4230/LIPIcs.AFT.2026.15`, arXiv `2603.22596`. It uses a pairwise Ising model and discusses approximate inference by loopy belief propagation. Its pairwise sufficient-statistic count is not an exact-inference theorem for arbitrary source constraints. The factor-graph proposal should be compared against that actual model and against variable elimination, rather than an invented claim that every higher-order dependency is absent.

Primary references:

- [ParlayMarket publisher record](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.AFT.2026.15)
- [ParlayMarket full text](https://arxiv.org/html/2603.22596v1)
- [Wainwright and Jordan, Graphical Models, Exponential Families, and Variational Inference](https://www.cs.columbia.edu/~blei/fogm/2020F/readings/WainwrightJordan2008.pdf)

## 2. Statistical structure does not prove zero overfitting or a universal information ratio

One parameter can overfit. Fit a Bernoulli probability by maximum likelihood after observing only successes. The fitted value is `1`; if the next outcome is a failure, its log loss is infinite. This occurs with positive probability when the true probability is `1/2`. A small parameter count can improve statistical efficiency under a correctly specified and identifiable model; it is not an absence-of-overfitting theorem.

Higher-order structure can matter without changing any pairwise marginal. On three bits define

\[
P_\varepsilon(y)=\frac18\left(1+\varepsilon(-1)^{y_1+y_2+y_3}\right),\qquad |\varepsilon|<1.
\]

Every one-bit and two-bit marginal is uniform, because summing over an omitted bit cancels the parity term. The pairwise maximum-entropy fit is consequently uniform. Its KL error is

\[
D(P_\varepsilon\|U)
=\tfrac12(1+\varepsilon)\log(1+\varepsilon)
 +\tfrac12(1-\varepsilon)\log(1-\varepsilon)>0
\]

for nonzero `ε`. This proves a possible modeling failure. It does not establish that a reported proportion of higher-arity source formulas equals the proportion of probability mass, information, prediction error, or economic value missed by a pairwise model.

The correct Fisher-information statement is data processing. Suppose a regular parametric experiment has score `S_θ(X)=∂_θ log p_θ(X)`, with differentiation and conditional expectation justified, and observe only `Y=T(X)`. Differentiating the marginal density gives

\[
S_\theta^Y(Y)=\mathbb E_\theta[S_\theta(X)\mid Y].
\]

Since scores have mean zero, the conditional variance identity yields

\[
I_X-I_Y
=\mathbb E_\theta\!\left[\operatorname{Cov}_\theta(S_\theta(X)\mid Y)\right]\succeq0.
\]

So observing the underlying transition can retain information discarded by a settled digital payoff. Equality is possible, and no fixed gain follows. In the drift model `Z_t=θt+σB_t` with known `σ`, the full continuous path over a fixed horizon `T` and its endpoint both have Fisher information `T/σ²`: independent Gaussian increments contribute `ΣΔt/σ²`, and the Brownian bridge remaining after conditioning on the endpoint is independent of `θ`. Observing only the sign of the endpoint has, at `θ=0`, information `2T/(πσ²)`: differentiate `P_θ(Z_T≥0)=Φ(θ√T/σ)` and use the Bernoulli information formula. The full-path/sign ratio is `π/2`, independent of how frequently you sample the path. Repeating the same transition observation under many overlapping labels does not multiply its information.

## 3. The exact KL dual for a soft bid/ask box

Work on a finite set `j=1,…,J`. Let `q0_j>0`, `Σq0_j=1`, `τ>0`, real feature values `φ_i(j)`, lower/upper quotes `b_i≤a_i`, and penalty weights `κ_i≥0`. For a probability vector `q`, set

\[
m_i(q)=\sum_jq_j\phi_i(j),\qquad
f_i(m)=\kappa_i\big[(b_i-m)_++(m-a_i)_+\big].
\]

The primal problem is

\[
J_* = \min_{q\in\Delta_J}
 \left\{\tau D(q\|q_0)+\sum_i f_i(m_i(q))\right\}.
\]

This is a *penalty* for leaving the quote interval. It is not a hard requirement to lie inside it, and quotes do not automatically become statements about a physical probability law.

### Scalar conjugate, including the missing support term

Let `σ_[b,a](ν)=aν` if `ν≥0`, and `bν` if `ν<0`. Equivalently,

\[
\sigma_{[b,a]}(\nu)=\frac{a+b}{2}\nu+\frac{a-b}{2}|\nu|.
\]

For `f(m)=κ dist(m,[b,a])`,

\[
f^*(\nu)=\begin{cases}\sigma_{[b,a]}(\nu),&|\nu|\le\kappa,\\+\infty,&|\nu|>\kappa.\end{cases}
\]

To prove it, if `ν>κ`, take `m→+∞`: `νm-f(m)=(ν-κ)m+κa→∞`. If `ν<−κ`, take `m→−∞`. For `|ν|≤κ`, the supremum over `m∈[b,a]` is the interval support function; outside the interval the additional slope cannot increase that value. The endpoints `m=a` when `ν≥0` and `m=b` when `ν<0` attain it. Thus

\[
f(m)=\max_{|\nu|\le\kappa}\{\nu m-\sigma_{[b,a]}(\nu)\}.
\]

A bounded multiplier without the support term is the conjugate of a different penalty. The scalar inequality used by the checker is `νm−σ_[b,a](ν)≤f(m)` for every `|ν|≤κ`.

### Entropic minimization and strong duality

For a multiplier vector `ν` in the box `|ν_i|≤κ_i`, define

\[
Z(\nu)=\sum_jq_{0j}\exp\left(-\frac{\nu\cdot\phi(j)}\tau\right),\qquad
q_j^\nu=\frac{q_{0j}e^{-\nu\cdot\phi(j)/\tau}}{Z(\nu)}.
\]

Expansion of the logarithms gives, for every probability vector `q`,

\[
\tau D(q\|q_0)+\nu\cdot m(q)
=\tau D(q\|q^\nu)-\tau\log Z(\nu).
\]

Gibbs' inequality `D(q||r)≥0` follows directly from `log t≤t−1`: for positive `q_j`, apply it to `r_j/q_j`, multiply by `−q_j`, and sum; zero `q_j` contribute zero and preserve the inequality. Equality holds exactly at `q=r` when both are probability laws and `r` is positive. Hence the minimum of the left side is `−τ log Z(ν)`.

The exact dual is

\[
\boxed{\quad J_* = \max_{|\nu_i|\le\kappa_i}
\left[-\tau\log\sum_jq_{0j}e^{-\nu\cdot\phi(j)/\tau}
 -\sum_i\sigma_{[b_i,a_i]}(\nu_i)\right].\quad}
\]

Here both optima are attained. The primal is continuous and strictly convex on the compact simplex. Its minimizer is positive: moving a small mass `ε` into a zero coordinate changes entropy by `τε log ε+O(ε)`, while the finite feature penalty changes by only `O(ε)`, so a boundary point cannot minimize. At the positive minimizer, convex first-order optimality gives a multiplier `ν_i∈∂f_i(m_i(q))` and a normalization multiplier `η` such that

\[
\tau(1+\log(q_j/q_{0j}))+\nu\cdot\phi(j)+\eta=0.
\]

Solving these equations gives `q=q^ν`, with `|ν_i|≤κ_i`. The scalar subgradient condition gives equality in every scalar Fenchel inequality. The following identity then proves equality of primal and dual values, and also proves weak duality for all proposed values:

\[
J(q)-D(\nu)
=\tau D(q\|q^\nu)+
\sum_i\left[f_i(m_i(q))-\nu_i m_i(q)+\sigma_{[b_i,a_i]}(\nu_i)\right]\ge0.
\]

For a nondegenerate interval, an interior moment has `ν_i=0`; a moment above the ask has `ν_i=κ_i`; a moment below the bid has `ν_i=−κ_i`. If `0<ν_i<κ_i`, the moment is exactly the ask; the corresponding negative interval selects the bid. Endpoints admit their usual subgradient intervals. A degenerate interval has the absolute-value subgradient instead.

The soft optimum can remain outside the quote box. With `q0(1)=0.8`, quote interval `[0.4,0.6]`, `τ=1`, and `κ=0.1`, the optimal multiplier is `0.1` and the fitted success probability is `4e^(−0.1)/(1+4e^(−0.1))≈0.7835`, still above the ask. Replacing the penalty by a hard box creates a different problem, with unbounded multipliers and additional boundary/attainment questions.

### A code-ready certificate requiring no exponential kernel

Choose any *positive normalized rational* reference vector `r`, any rational `ν` with `|ν_i|≤κ_i`, and use the existing exact logarithm interval checker to prove

\[
A\le\tau\log(r_j/q_{0j})+\nu\cdot\phi(j)\quad\text{for every }j.
\]

Then a certified global lower bound is

\[
\boxed{L=A-\sum_i\sigma_{[b_i,a_i]}(\nu_i)\le J_*.}
\]

Indeed,

\[
\tau D(q\|q_0)+\nu\cdot m(q)
=\tau D(q\|r)+\sum_jq_j[\tau\log(r_j/q_{0j})+\nu\cdot\phi(j)]\ge A.
\]

Add the scalar Fenchel bounds and rearrange. Any feasible rational candidate `q` gives an upper bound by evaluating its objective with upper log enclosures; a zero candidate mass contributes exactly zero. This produces a checked interval `[L,U]` on the optimum using rational arithmetic, logarithm intervals, and exact finite sums. It does not assume the proposed `r` is the Gibbs optimizer, and it does not require trusting numerical exponentials.

The finite support must still be the law claimed by the issuer. Discretizing a continuous latent law changes the problem unless a separate integration enclosure or pushforward error certificate justifies the substitution.

## 4. Wasserstein worst log utility: weak certificates first

Fix a proposed portfolio `θ` and write `f(y)=log W_θ(y)`. Let the reference law be

\[
P_0=\sum_{s=1}^S w_s\delta_{x_s},\qquad w_s\ge0,\quad\sum_sw_s=1,\quad x_s\in\Gamma.
\]

Let `f` and the nonnegative costs `c_s` be measurable, with `c_s(x_s)=0`. A transport plan can be written as a target probability law `Q_s` for each reference atom. Integrals below must be defined; the bounded-below premise of the strong-duality theorem suffices. Define

\[
R(\rho)=\inf\left\{\sum_sw_s\int f(y)Q_s(dy):
\sum_sw_s\int c_s(y)Q_s(dy)\le\rho\right\}.
\]

For every `λ≥0`, define

\[
D(\lambda)=-\lambda\rho+
\sum_sw_s\inf_{y\in\Gamma}\{f(y)+\lambda c_s(y)\}.
\]

Then `D(λ)≤R(ρ)`. For every feasible plan, integrate the pointwise lower bounds to obtain

\[
\sum_sw_s\inf_y(f+\lambda c_s)
\le\sum_sw_s\int f\,dQ_s+\lambda\sum_sw_s\int c_s\,dQ_s
\le\sum_sw_s\int f\,dQ_s+\lambda\rho.
\]

Subtract `λρ` and take the infimum over feasible plans. This proof requires no strong-duality theorem and no trusted minimizer.

### Strong duality for a positive budget: an elementary finite-empirical theorem

Assume that `f` is real-valued and bounded below on `Γ`, every pointwise cost `c_s(y)` is finite, and the zero-cost reference points above are available. For every `ρ>0`,

\[
R(\rho)=\max_{\lambda\ge0}D(\lambda).
\]

The primal need not attain its infimum. To prove the equality, first note that `R(u)` is finite for all `u≥0`: the lower bound on `f` bounds it below and the reference plan bounds it above. Mixing two transport plans mixes their costs and utilities, so `R` is convex; enlarging the budget makes it nonincreasing. A finite convex function has a supporting slope at the interior point `ρ>0`. Write that slope as `−λ` with `λ≥0`. Its supporting-line inequality is

\[
R(u)\ge R(\rho)-\lambda(u-\rho)\qquad(u\ge0).
\]

For `u=0`, this follows by taking the right limit and using `R(0)≥R(0+)`; no continuity at zero is being assumed. Every finite-cost plan of cost `u` and utility `v` therefore satisfies `v+λu≥R(ρ)+λρ`. Taking the unconstrained infimum over plans yields

\[
\sum_sw_s\inf_y(f(y)+\lambda c_s(y))\ge R(\rho)+\lambda\rho.
\]

The unconstrained infimum separates by reference atom; approximate each pointwise infimum by a point mass, whose cost is finite. This proves the displayed inequality even if an inner minimizer does not exist. Together with weak duality it proves equality and existence of a finite dual maximizer. The strict budget slack supplied by the zero-cost reference plan is what makes this argument work at positive radius.

The bounded-below assumption is substantial for logarithmic utility. `W_θ(y)≥ε>0` supplies it. Pointwise positivity `W_θ(y)>0` alone on a noncompact set does not provide a uniform bound. More general growth conditions can replace the assumption, but must be checked; an unqualified formula is not the theorem.

### Primal attainment is a separate issue

On compact `Γ`, a lower-semicontinuous bounded-below utility and lower-semicontinuous transport cost give existence by compactness and lower semicontinuity of the integrals. On a closed proper metric space with ground cost `d^p`, a bounded transport budget gives tightness; the same argument uses Prokhorov compactness and the lower-semicontinuity/Portmanteau inequality. An arbitrary noncompact space or bounded metric need not have this property.

For a concrete failure, take `Γ=[0,∞)`, metric `d(x,y)=min(|x−y|,1)`, reference `δ_0`, budget `1`, and `f(y)=e^(−y)`. Every point mass is feasible and their utilities approach zero as `y→∞`. No probability law attains zero because `f` is strictly positive everywhere. The dual value is zero at `λ=0`; strong duality holds but primal attainment fails. One can realize this as log utility by setting `W(y)=exp(e^(−y))`.

### Radius zero needs its own statement

For a metric cost, the primal at radius zero is exactly the reference law. If `f` is bounded below and lower semicontinuous at each reference atom, then

\[
\inf_y[f(y)+\lambda d(x_s,y)]\uparrow f(x_s)
\quad\text{as }\lambda\to\infty,
\]

so the dual supremum equals the primal. To prove convergence, choose a neighborhood of `x_s` on which `f(y)≥f(x_s)−ε`; outside it, a sufficiently large `λ` makes the global lower bound plus transport penalty exceed `f(x_s)−ε`. The value at `y=x_s` supplies the reverse bound.

A finite maximizing multiplier need not exist even on a compact set. Take `Γ=[0,1]`, reference `δ_0`, `f(x)=−√x`, and budget zero. The primal is zero, while

\[
\inf_{x\in[0,1]}[-\sqrt x+\lambda x]
=\begin{cases}\lambda-1,&0\le\lambda\le1/2,\\-1/(4\lambda),&\lambda\ge1/2.\end{cases}
\]

Every finite multiplier gives a negative number. The supremum is zero only in the limit. At a positive budget `ρ≤1`, the primal is `−√ρ`, attained at `δ_ρ`, with dual multiplier `1/(2√ρ)`.

Without lower semicontinuity at a reference atom, even equality can fail at radius zero. Let `f(0)=0` and `f(x)=−1` for every `x>0`, with cost `|x|` and reference `δ_0`. The primal is zero; every finite multiplier has inner infimum `−1`; the dual supremum is `−1`. Section 7 gives the same phenomenon for an ordinary digital payoff at its strike.

For a genuinely finite metric support, radius-zero equality and finite dual attainment do hold: choose `λ` at least as large as every positive ratio `(f(x_s)−f(y))/d(x_s,y)`. Then each reference point minimizes its own inner expression. A continuous underlying price space cannot be silently replaced by this finite case.

Primary references for the broader transport-duality theory:

- [Blanchet and Murthy, Quantifying Distributional Model Risk via Optimal Transport](https://web.stanford.edu/~jblanche/papers/DR_Model_Risk_OT.pdf), *Mathematics of Operations Research* 44(2), 2019. Its positive-radius assumptions and its discussion of attainment matter; its supremum-loss semicontinuity direction reverses when applied to infimum utility.
- [Mohajerin Esfahani and Kuhn, Data-driven distributionally robust optimization using the Wasserstein metric](https://arxiv.org/abs/1505.05116), *Mathematical Programming* 171, 2018. Its tractable reformulations have structural assumptions.

### Exact lower and upper certificates

Supply rational `λ≥0`, rational potentials `h_s`, and a verified universal statement

\[
\forall s,\ \forall y\in\Gamma:\qquad
h_s\le\log W_\theta(y)+\lambda c_s(y).
\]

Then `L=Σ_s w_s h_s−λρ` is a lower bound on the robust utility. For finite target support, the numerical certificate is exactly the `transport_lower_certificate` theorem in the companion Lean file. A factor-space, interval, or symbolic certificate can discharge the universal inner inequality without enumerating the worlds, provided its coverage map really covers the source `Γ`.

An upper bound needs a feasible *actual transport*: nonnegative rational masses `π_sj`, row sums `Σ_jπ_sj=w_s`, target points `y_j∈Γ`, and total cost at most `ρ`. Evaluating `Σ_sjπ_sj log W_θ(y_j)` with upper log intervals gives `U`. An unattained inner infimum is a valid lower-bound ingredient; it is not a feasible primal witness.

The result `[L,U]` brackets the robust utility of the fixed portfolio `θ`. Certifying that `θ` is optimal over a trade relaxation also needs an upper bound covering that entire relaxation, for example an adverse feasible law plus the existing exact concave tangent/LP certificate. Fixed-portfolio evaluation does not prove optimal trade selection.

The `S` outer terms do not make the inner oracle cheap. A governing factor graph can encode a hard discrete optimization problem. The advantage is a smaller certificate interface and the ability to exploit real structure, with the difficult universal statement exposed rather than hidden.

## 5. Hard solvency remains a universal source and execution statement

Let the governing set contain a safe world and a ruin world, while the reference law gives probability one to the safe world and the Wasserstein budget is zero. Expected log utility can be finite even though a source-admissible world has nonpositive wealth. A zero-probability source branch remains a hard constraint.

With positive radius, finite transport cost to every world, and genuine extended log utility `log 0=−∞`, the adversary can put a sufficiently small positive mass on a terminal ruin world and make robust utility `−∞`. Under those additional assumptions the robust objective detects terminal ruin. That observation does not prove available cash or maintenance at every execution prefix, and does not cover a ruin branch omitted from `Γ`, an infinite transport cost, or a softened/approximated logarithm.

For example, a native act can require an immediate cash payment of `1` from an account with zero available cash and receive `3` later in every terminal world. Terminal wealth is positive. The initial payment is still unfunded. The checker must cover native account/pool/asset coordinates, rounded cumulative fees, still-live reservations, fill and cancel uncertainty, delayed postings, and every admissible ordered prefix of the complete act. A terminal probability calculation is not that certificate.

The useful factor-space safety witness is an affine lower bound `d+c·z` on the true native slack, with a checked source-world-and-prefix map into `Az=b,z≥0`. A signed dual vector `u` satisfying `Aᵀu≤c` proves

\[
d+c\cdot z\ge d+u\cdot Az=d+u\cdot b.
\]

Checking `d+u·b≥0` establishes the bound for all covered worlds and prefixes. For a fixed hot-path reserve `R`, apply this to the slack `R−nativeCost`; rounded or capped fees require a proved affine enclosure. The compiler's correspondence to the native slack is part of the theorem, not a label attached to an arbitrary LP objective.

## 6. Transition calibration transfers to new contracts under one simultaneous coverage event

The existing `S1.CanonicalRealization.markovL1Contraction` proves that a row-stochastic kernel contracts the L1 distance between probability vectors. `compositionalAbstractionErrorBound` proves that *uniform row* L1 errors add under composition. The quantity is a distance between laws. A mean absolute error of physical-state predictions, an average calibration error over visited states, or an empirical residual statistic is a different object.

### Exact coverage transfer

Fix a filtered physical process, a sufficient state or the complete observable history, a finite future horizon, and a shared nonanticipating policy if actions affect transitions. Let `Θ` index persistent candidate laws: the same candidate identity must determine all of its relevant conditional kernels. Suppose a time-uniform confidence procedure yields sets `C_n⊆Θ` with

\[
\Pr\{\theta_*\in C_n\text{ for every decision time }n\}\ge1-\alpha.
\]

Membership must mean that the true initial law and all relevant time/state/history/action conditional transition laws are covered. The family must describe the physical law of the observable process, and its path construction must respect the governing source support `Γ`. Define the path credal set at time `n` as the laws induced by `θ∈C_n` under the bound starting information, policy, and horizon.

On the one event `E={θ_*∈C_n for all n}`, the true future path law belongs to every such set, by its construction. For *every measurable* source-bound payoff map `T` on those paths, its true law consequently belongs to the pushforward credal set

\[
T_\#\mathcal K_n=\{T_\#P:P\in\mathcal K_n\}.
\]

This is a pathwise implication on the same event `E`, so it covers previously unquoted strikes and combinations simultaneously. It does not require a fresh union bound for each payoff map. The new map must use the already-covered physical coordinates and horizon and the correct governing contract interpretation. A new expiry beyond the covered dynamics, a new oracle, a new action regime, or an unseen state with unrestricted transition law is outside the premise.

One can safely enlarge the persistent family to a rectangular family that permits each conditional row to vary independently; that enlargement still contains the true law if all rows are covered. It can be conservative, and it is not evidence that the rows arise from one persistent hypothesis. Shrinking to a convenient cross-row combination without a coverage proof is unsafe.

### Approximate coverage and finite-horizon error

Let two path laws use initial distributions `p0,q0` and conditional kernels `P_k(·|h),Q_k(·|h)` on histories. If

\[
\operatorname{TV}(p_0,q_0)\le\delta_0,\qquad
\sup_h\operatorname{TV}(P_k(\cdot\mid h),Q_k(\cdot\mid h))\le\varepsilon_k,
\]

then

\[
\operatorname{TV}(P_{0:T},Q_{0:T})
\le\min\{1,\delta_0+\sum_{k=0}^{T-1}\varepsilon_k\}.
\]

For the inductive step, insert `qP` between `pP` and `qQ`:

\[
\operatorname{TV}(pP,qQ)
\le\operatorname{TV}(pP,qP)+\operatorname{TV}(qP,qQ)
\le\operatorname{TV}(p,q)+\sum_hq(h)\operatorname{TV}(P_h,Q_h).
\]

The first bound is Markov contraction; the second follows by summing the absolute values of the row differences and the triangle inequality. The uniform bound supplies `ε_k`. Applying this to history-augmented states proves the path statement. The companion Lean proof formalizes the uniform L1 induction for arbitrary finite horizons and the deterministic payout contraction.

A maximal coupling gives the slightly sharper bound `1−(1−δ0)∏_k(1−ε_k)`: couple the initial states with failure probability `δ0`; while histories agree, couple the next transitions with failure probability at most `ε_k`. The probability of any failure bounds the TV distance. For general spaces this statement uses the existence of measurable couplings; finite state spaces have no such issue.

The weighted bound in the inductive display can be more useful than a worst-row bound, but the weights are the *relevant current path distribution*. An error averaged under a historical sampling policy cannot replace them without an occupancy or change-of-measure argument.

Pushforward cannot increase TV, because `|T#P(A)−T#Q(A)|=|P(T^(−1)A)−Q(T^(−1)A)|≤TV(P,Q)`. Hence all those contract laws inherit the same bound. For a payoff bounded in `[a,b]`, the expectation error is at most `(b−a)TV(P,Q)`, by the layer-cake representation of the rescaled payoff. If the payoff interpretation itself has a uniform error `η`, add `η`; numerical state closeness alone does not bound a discontinuous digital payoff.

### Why endpoint or average calibration does not suffice

The paths `(0,+1,0)` and `(0,−1,0)` have identical final state distributions, but a barrier payoff `1{max_t X_t≥1/2}` differs with probability one. Multi-time products, barriers, running averages, and path-dependent source rules need an augmented state or a certified block-path kernel.

Two models can agree on every observed transition from state `0` under action `a0`, yet have opposite outcomes from state `1` or under action `a1`. No observation confined to the first state/action distinguishes them. They can also agree on the entire past and diverge after an unmodeled regime change. These are direct nonidentifiability counterexamples to guaranteed extrapolation into arbitrary future states, actions, or horizons.

A finite calibration basis can hide conditional errors. Within one tested bucket, let an untested binary history feature select success probability `0.9` or `0.1`, while the forecast is `0.5`; average calibration in the bucket is exact when the subgroups have equal frequency. Conditional errors are `0.4`. Volatility, moneyness, and regime features are useful tests, but a finite set of moment restrictions does not by itself establish uniform conditional-kernel coverage.

### What the e-process must prove

For each persistent null law `θ`, a nonnegative process `E_n(θ)` with initial value at most one and valid conditional supermartingale increments gives `P_θ(sup_n E_n(θ)≥1/α)≤α`. Inverting this test gives `C_n={θ: max_{m≤n}E_m(θ)<1/α}` and the simultaneous coverage event used above. This is a theorem *conditional on validity under the actual filtration and inclusion of the true law in the model class*.

Overlapping horizons do not invalidate all sequential testing, but marginal fairness alone does not permit multiplying the tests. If `Z` is a fair sign and `B=1+cZ`, then `E[B]=1` while reusing it twice gives `E[B²]=1+c²>1`. The second use is not conditionally fair after the first observation is revealed. Escrowing commitments addresses resource accounting; the joint e-process still needs its conditional validity proof. Mixtures of valid e-processes with fixed nonnegative weights summing to one remain valid. Separately tested families can use error allocations `α_j` with `Σ_jα_j≤α` and a union bound. The confidence-sequence literature establishes the methodology, not the missing physical-model premise.

Primary references:

- [Howard, Ramdas, McAuliffe, and Sekhon, Time-uniform, nonparametric, nonasymptotic confidence sequences](https://arxiv.org/abs/1810.08240), *Annals of Statistics* 49(2), 2021.
- [Rischel and Weichwald, Compositional abstraction error and a category of causal models](https://proceedings.mlr.press/v161/rischel21a.html), UAI 2021.

## 7. The KL chain rule, direct horizons, and the exact digital inner problem

### The KL improvement has a precise premise

For finite histories with `P≪Q`, factor the path probabilities into the initial law and successive conditional laws. Taking logarithms of the likelihood ratio and expectation under `P` gives

\[
D(P_{0:T}\|Q_{0:T})=D(p_0\|q_0)+
\sum_{k=0}^{T-1}\mathbb E_{P(H_k)}
D(P_k(\cdot\mid H_k)\|Q_k(\cdot\mid H_k)).
\]

This is an equality, obtained by finite summation and conditional expectation. With the same nonanticipating action policy, its action probabilities cancel in the likelihood ratio. Different policies add their own conditional KL terms. A reverse-KL bound is also possible, but reverses the conditional expectations and the direction of every KL term.

If the initial KL is at most `η0` and every relevant conditional KL is at most `η_k`, Pinsker's inequality yields

\[
\operatorname{TV}(P_{0:T},Q_{0:T})
\le\min\left\{1,\sqrt{\frac{\eta_0+\sum_k\eta_k}{2}}\right\}.
\]

For completeness, Pinsker can be reduced by data processing to the event `A` achieving the TV difference. For Bernoulli probabilities `p,q`, the function `d(p||q)−2(p−q)²` is zero with zero derivative at `p=q`, and its second derivative in `p` is `1/[p(1−p)]−4≥0`. Thus `d(p||q)≥2(p−q)²`; taking the supremum over events proves the inequality. The finite chain-rule proof and this argument require no Markov assumption when the conditioning variable is the full history.

For `T` steps with initial KL zero and per-step conditional KL at most `η`, first applying Pinsker to each step and then adding TV errors gives `T√(η/2)`. Applying the KL chain rule first gives `√(Tη/2)`. The uncapped expressions differ by `√T`, which is `30` at `T=900`. This is a correct comparison *under the same KL premise*. Replacing a per-step TV or L1 error numerically called `η` by a KL bound of the same number is not justified. The caps at one can also remove the apparent factor improvement.

### Direct horizon tests and binary decomposition

A directly covered `Δ`-horizon conditional kernel can evaluate an endpoint contract at that horizon without accumulating `Δ` one-step bounds. If coherent conditional kernels are available for all block lengths `2^j`, write an integer horizon in binary and compose at most `⌊log2 T⌋+1` blocks. Every block must be valid at its actual start history, time, and action regime. Its error enters the composition bound. Endpoint kernels alone still do not determine path-dependent payoffs.

The list `1 second, 15 seconds, 1 minute, 5 minutes, 15 minutes, 1 hour, 1 day` is not a dyadic family. A fixed list of horizons does not prove an `O(log T)` construction for arbitrary `T`. Nor does direct testing produce independent observations from overlapping windows or a universal factor-of-10,000 reduction in sample requirements. The genuine benefit is reusing already-covered physical dynamics across many payoff maps, subject to the identifiability and coverage premises in Section 6.

### Digital wealth: the exact infimum and its boundary

Let `b(x)=1{x≥K}`. Assume wealth depends on `x` *only* through this digital: `f(x)=ℓ_b(x)` for fixed finite values `ℓ0=log W0` and `ℓ1=log W1`. For reference `x_s∈Γ`, put `b_s=b(x_s)` and

\[
\delta_\Gamma(x_s)=\inf\{|y-x_s|:y\in\Gamma,\ b(y)\ne b_s\}.
\]

If the opposite cell is empty, treat its candidate value as `+∞`. Otherwise, for `λ>0`,

\[
\boxed{\inf_{y\in\Gamma}\{\ell_{b(y)}+\lambda|y-x_s|\}
=\min\{\ell_{b_s},\ \ell_{1-b_s}+\lambda\delta_\Gamma(x_s)\}.}
\]

The current cell contains `x_s`, so its minimum is `ℓ_b_s` at zero cost. The opposite cell has constant utility, so its infimum is its constant utility plus `λ` times the distance infimum. Taking the infimum over the union of the cells proves the formula. At `λ=0`, use the minimum of the utility values of the *nonempty* cells; do not evaluate `0·∞` as zero.

For `Γ=ℝ`, `δ_Γ(x_s)=|K−x_s|`. If `x_s<K`, the opposite cell `[K,∞)` contains its nearest point `K`. If `x_s≥K`, the opposite cell `(-∞,K)` is open at its nearest boundary; the distance infimum is not attained. When its branch is strictly better and `λ>0`, the complete inner infimum is not attained either. This does not affect a certified lower bound. It does prevent using the boundary as a feasible adverse-world witness.

If the source excludes a region around the strike or excludes the opposite outcome entirely, the actual distance can be greater than `|K−x_s|` or infinite. The `O(1)` formula requires that this source-constrained distance be available. With cost `|x−y|^p`, the transport term is `λδ_Γ(x_s)^p`.

The zero-radius discontinuity is economically concrete. Let `x_s=K`, `ℓ1>ℓ0`, and `Γ=ℝ`. The radius-zero primal is `ℓ1`, because the only zero-cost target is the reference point, which is in the `≥K` cell. Every finite `λ` has inner infimum `ℓ0`, approached from below the strike. The dual supremum is consequently `ℓ0<ℓ1`: a true duality gap. For any positive radius, moving the reference atom a sufficiently small distance below the strike is feasible and attains `ℓ0`; the positive-radius theorem applies. A radius-zero implementation should evaluate its known reference law directly or use a theorem whose lower-semicontinuity premise actually holds.

For `J` ordered thresholds of one scalar underlier, if wealth is constant on the resulting cells, there are at most `J+1` distinct cells. The exact inner expression is the minimum over these cells of `ℓ_cell+λ dist(x_s,Γ∩cell)`, with the same empty-set and attainment qualifications. There are not `2^J` independent digital patterns: ordered thresholds constrain which patterns can occur. Several underliers, a path functional, continuous mark-to-market wealth, or other factor-dependent costs require the corresponding richer optimization.

### Anti-concentration converts Wasserstein distance into digital-probability error

Let `X∼P`, `Y∼Q`, and `W1(P,Q)≤ρ`. For a coupling with expected distance at most `ρ` and any `ε>0`, a digital mismatch implies either `|X−K|≤ε` or `|X−Y|>ε`: outside the strike band, a move of at most `ε` cannot cross the strike. Hence

\[
|P(X\ge K)-Q(Y\ge K)|
\le P(|X-K|\le\varepsilon)+\frac\rho\varepsilon.
\]

If the Wasserstein infimum is not attained, use couplings with cost at most `ρ+δ` and let `δ↓0`. Suppose the source reference law has the explicit anti-concentration property

\[
P(|X-K|\le\varepsilon)\le M_K\varepsilon\qquad\text{for every }\varepsilon>0.
\]

For `M_K,ρ>0`, choose `ε=√(ρ/M_K)` to obtain

\[
\boxed{|P(X\ge K)-Q(Y\ge K)|\le\min\{1,\ 2\sqrt{M_K\rho}\}.}
\]

The proof is a union bound and Markov's inequality, followed by minimizing `M_K ε+ρ/ε`. If the anti-concentration condition is known only for `ε≤ε0`, the displayed optimized constant is justified only when `√(ρ/M_K)≤ε0`; otherwise retain the infimum over that interval, for example `M_Kε0+ρ/ε0`. If a density is bounded by `D` on a two-sided neighborhood, the above band convention gives `M_K=2D`. A one-sided probability-shift bound can use a one-sided band convention with a different constant. Those conventions must not be interchanged.

A positive atom *at the strike* makes any finite `M_K` impossible: its mass survives as `ε↓0`. Atoms away from the strike do not. A finite empirical law whose support stays a positive distance from the strike has a finite such bound, even though it is discrete. The divergence at a strike atom agrees with the zero-radius discontinuity above. Anti-concentration is a condition on the physical reference law, not a property created by the transport solver.

Primary reference for the information-theoretic ingredients:

- [Polyanskiy and Wu, Information Theory: From Coding to Learning](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), author text, chain rules and Pinsker's inequality.

## 8. Minimal implementation contract

The implementable contribution is a background certificate producer with independently checked bounds, not a new source of authority for the hot path.

1. Bind the persistent physical-law identity, actual reference measure, source `Γ`, native coordinate dictionary, evaluation time, and the exclusive evidence cut. Record whether latent conditioning preserves or changes the latent marginal.
2. Carry a checked factor decomposition or a universal support certificate. A sampled or quadrature support is not automatically the governing support. Retain all zero-probability hard branches.
3. For soft-box KL fitting, supply rational `ν,r,A` and log interval witnesses, then check the full lower certificate and a feasible candidate upper bound. Quote penalties stay distinct from calibrated physical-law coverage.
4. For Wasserstein evaluation, supply rational `λ,h_s` and universal inner certificates. An upper bound must use a feasible actual transport plan, including actual target worlds in `Γ`. Handle radius zero and digital boundary conventions explicitly.
5. For transition transfer, bind the common time-uniform coverage event to a persistent kernel family, actual state/history/action domains, initial law, horizon, and source-bound payoff map. Distinguish law L1, law KL, physical state error, and empirical calibration moments.
6. Independently certify the native slack at every admissible execution prefix of the complete act. The factor dual may produce a conservative exact reserve; the fixed-width hot checker consumes an outward enclosure with custody/source bindings.

This establishes a useful route to new strikes and combinations before their own settlements have accumulated: reuse a genuinely covered underlying path law, push it through the governing payoff map, and certify its robust valuation and native funding separately. The proofs do not establish a universal runtime or sample-count multiplier, zero overfitting, unrestricted extrapolation, or automatic tractability of high-treewidth source constraints.
