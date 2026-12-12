# What a common semiring elimination engine proves

One factor graph and elimination schedule can support several exact calculations when each calculation supplies a commutative semiring and the factors represent the intended quantity. This is the generalized distributive law and bucket-elimination framework, rather than a new tractability theorem. The algebra justifies reuse of the engine; source coverage and induced width determine what that reuse establishes and costs. See [Aji–McEliece (2000)](https://authors.library.caltech.edu/records/sw1pm-bwj40) and [Dechter (1999)](https://ics.uci.edu/~dechter/publications/r76A.pdf).

## 1. Elimination and the running-intersection proof

Let variables have finite domains and factors `φ_α(x_{S_α})` take values in a commutative semiring `(S,⊕,⊗,0,1)`. The target is

\[
F=\bigoplus_x\ \bigotimes_\alpha\phi_\alpha(x_{S_\alpha}).
\]

To eliminate variable `v`, multiply precisely the factors containing it and replace them with

\[
\psi(x_B)=\bigoplus_{x_v}\bigotimes_{\alpha:v\in S_\alpha}
\phi_\alpha(x_{S_\alpha}),\qquad
B=\left(\bigcup_{\alpha:v\in S_\alpha}S_\alpha\right)\setminus\{v\}.
\]

Every other factor is independent of `x_v`, so distributivity moves it outside that sum. Associativity and commutativity reorder the remaining finite operations. Thus one elimination preserves `F`; induction proves the complete algorithm. Retaining query variables proves the corresponding marginal expression.

For a tree decomposition, assign each factor to exactly one bag containing its scope. Require every variable's containing bags to form a connected subtree: the running-intersection property. A message from bag `u` to its parent is the sum over its bag variables outside the separator of its assigned factors times its child messages. Inductively, that message equals the product of all factors in the descendant subtree, summed over all variables internal to that subtree. Running intersection ensures that different child interiors are disjoint and that their only connections to the rest pass through the appropriate separators. Distributivity then proves the induction; the root produces `F`. Merely arranging factor nodes into a tree does not establish this separator condition.

With domain size at most `q`, `B` bags, `F` input factors, and largest bag size `w+1`, direct table evaluation takes `O((B+F)q^(w+1))` semiring operations. Polynomial multiplication, vector gradients, and rational bit complexity contribute their own operation costs. Width can grow with the number of variables; sparse factors do not imply small width. A uniform Boolean model with clause-indicator factors has partition function `#SAT/2^N`, so arbitrary hard support cannot acquire a polynomial exact algorithm through a carrier change.

## 2. Tropical elimination gives the factored minimum

Use `(ℝ∪{+∞}, min, +, +∞, 0)`. Since

\[
a+\min(b,c)=\min(a+b,a+c),
\]

this is a commutative semiring. Put zero on an allowed hard-factor assignment and `+∞` on an excluded one. If native slack is correctly represented as `d+Σ_α c_α(x_{S_α})`, elimination returns

\[
\min_{x\in\Gamma}\left[d+\sum_\alpha c_\alpha(x_{S_\alpha})\right].
\]

A nonnegative minimum proves the represented slack nonnegative everywhere in the compiled support. The support must include every admissible execution prefix, and the factorization must preserve native cash, rounded cumulative fees, reservations, and maintenance. A terminal payoff minimum cannot stand for that different statement.

These message tables are a dynamic-programming certificate. They do not automatically constitute an LP dual vector. That requires an explicit LP representation, a mapping from messages to multipliers, and checked dual feasibility. A separately established affine-support dual remains a valid alternative.

## 3. Expectation pairs and log-domain arithmetic

For fixed differentiable parameters, use pairs `(z,g)∈ℝ_+×ℝ^d` with

\[
(z,g)\oplus(z',g')=(z+z',g+g'),\qquad
(z,g)\otimes(z',g')=(zz',z'g+zg').
\]

The identities are `(0,0)` and `(1,0)`. Distributivity follows by expansion; either association of a triple product gives second coordinate `zz'g''+zz''g'+z'z''g`. Seeding each factor with `(a_θ,∇a_θ)` therefore yields `(Z_θ,∇Z_θ)` by the sum and product rules. If `Z_θ>0`, division gives `∇log Z_θ`. This is the established expectation-semiring/automatic-differentiation construction; see [Li–Eisner (2009)](https://aclanthology.org/D09-1005/).

It evaluates derivatives at the supplied parameters. It neither solves the parameter optimization nor certifies its optimum. A `d`-component gradient costs at least its vector operations; arbitrary collections of marginals are not free outputs of a fixed-size pair. Junction-tree messages can efficiently produce bag marginals, while larger query scopes and output size need their own accounting.

The log-domain carrier `ℝ∪{−∞}` uses `a⊕b=log(e^a+e^b)`, `a⊗b=a+b`, zero `−∞`, and one `0`. Exponentiation maps these operations to ordinary nonnegative sum and product, proving every semiring law. It computes the same partition function in logarithmic coordinates. Floating-point implementations still require numerical error control; the algebra does not certify rounded arithmetic.

Log partition is also not expected log wealth. For equally likely wealths `1` and `4`, `E log W=log 2`, while `log E W=log 2.5`. One can obtain expected utility from `Z(t)=E exp(t log W)` by differentiating `log Z(t)` at zero, but the construction must actually represent `log W`. If wealth is a sum of positions, its logarithm is generally not a sum of local factors. A count or wealth state may make the representation efficient; an unrestricted aggregate-wealth factor can enlarge the width. The same schedule is justified only when every requested quantity has the claimed factorization.

## 4. A truncated count polynomial needs a separate normalizer

Let `P_m` be nonnegative coefficient polynomials truncated above degree `m`: add coefficientwise and multiply by convolution, discarding terms of degree greater than `m`. Truncation commutes with addition and multiplication because all degrees are nonnegative; a discarded high-degree term cannot later contribute to a lower degree. Thus `P_m`, commonly written `ℝ_+[z]/(z^(m+1))`, is a commutative semiring.

Use the direct-product semiring `ℝ_+×P_m`, with componentwise operations. Seed a local weight `a` and local miss count `c` with `(a,a z^c)`. If counts add exactly once across the factors, elimination produces

\[
\left(Z,\ G_{\le m}(z)\right),\quad
Z=\sum_xw(x),\quad
G_{\le m}(z)=\sum_{k=0}^m z^k\sum_{x:c(x)=k}w(x).
\]

Consequently, the probability of at most `m` misses is `G_{≤m}(1)/Z` when `Z>0`. The full generating polynomial satisfies `G(1)=Z`; its truncation generally does not. Indeed, `G=1` and `G=1+z^(m+1)` have identical truncations and different normalizers. The scalar component is essential when the base factor weights have not already been globally normalized. It also preserves the correct normalizer after hard conditioning.

A direct degree-`m` convolution costs `O((m+1)^2)` scalar operations; multiplication by a one-miss linear factor costs `O(m+1)`. Binary-variable bag elimination with general polynomial messages consequently costs `O((B+F)2^(w+1)(m+1)^2)` using direct convolution, before rational bit costs. That is an explicit structural bound, not a promise that every operation has the independent-Bernoulli linear-factor cost.

## 5. Intervals and lower expectations are different algebraic cases

Ordinary signed interval addition and multiplication are not distributive. Take `A=[−1,1]`, `B=[1,1]`, and `C=[−1,−1]`. Then

\[
A(B+C)=[0,0],\qquad AB+AC=[-2,2].
\]

So the exact semiring-elimination proof does not apply to that carrier. Interval calculations can remain sound outer bounds, but their values can depend on the chosen algebraic rearrangement.

Nonnegative endpoint intervals *do* form a semiring: `[a,b]⊕[c,d]=[a+c,b+d]` and `[a,b]⊗[c,d]=[ac,bd]`. Every law holds coordinatewise. This establishes exact computation in the interval carrier, not exact ranges under shared uncertainty. If `θ∈[1,2]`, factors `θ` and `3−θ` both have interval `[1,2]`; interval multiplication returns `[1,4]`, whereas their true product ranges only over `[2,9/4]`. Dependence was discarded.

An unspecified “Choquet semiring” has no correctness theorem. For the credal set `K={δ_a,δ_b}`, define lower expectation `E_*(X)=inf_{P∈K}E_P X`. With `X=(1,0)` and `Y=(0,1)`,

\[
E_*(X)=E_*(Y)=0,\qquad E_*(X+Y)=1.
\]

Lower expectation is not ordinary additive integration. Comonotone additivity of an appropriate Choquet integral does not supply unrestricted distributivity. A valid alternative must specify its carrier, operations, laws, and how it preserves the persistent joint credal set. Independent conditional minimizations can instead compute a rectangular enlargement, changing the objective.

## 6. A high-width fallback must return checked bounds

Tree-reweighted constructions can provide upper bounds on `log Z`; an actual feasible distribution in the Gibbs variational formula provides a lower bound. See [Wainwright–Jaakkola–Willsky (2005)](https://willsky.lids.mit.edu/publ_pdfs/180_pub_IEEE.pdf). Approximate pseudomarginals are not automatically such a feasible joint distribution. For minimum-energy problems, an LP relaxation gives a lower bound and a feasible source-world assignment gives an upper bound, after their respective certificates are checked.

A zero gap proves the represented optimal value; a nonzero gap remains an enclosure. For safety, a conservative universal lower bound may suffice without closing that gap. In both cases the source-to-factor correspondence must still cover all governing worlds and prefixes. Reusing one engine across valid carriers is a sound implementation improvement. It does not prove that every `2^N` dependency has disappeared.

## 7. What the checker must bind

The reusable engine should accept a factor dictionary and a validated decomposition: variable domains, factor scopes and assignment to bags, separators, and running intersection. Each carrier then supplies its own semantic interpretation and numerical checks. The tropical interpretation binds messages to native slack; the polynomial interpretation binds every miss marker once and retains `Z`; the derivative interpretation binds the parameter point and derivative seeds; interval output is explicitly an enclosure. All interpretations retain the governing source and evidence identity.

The checker can replay exact finite message equations, or validate one-sided message inequalities whose monotonicity proves the requested bound. A proposal's unverified messages, a successful floating-point iteration, or an unconstrained approximate marginal is insufficient. This separates the algebraic reuse that is proved from the source correspondence and numerical certificate that each economic claim still requires.
