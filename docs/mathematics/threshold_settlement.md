# Threshold combinations and graded top-k settlement: proofs and corrections

The binary identities and sharp upper bound are correct. They do not, by themselves, replicate the whole COMBOFLEX contract. The graded payoff has a different lower envelope, and the proposed hypersimplex/McCormick expression is a valid subhedge but is not that envelope. The stronger mixed binary/graded affine oracle can be proved, with explicit nonnegativity and boundary conditions. This section gives the proofs, including extremal distributions rather than only dominating portfolios.

## 1. The source-defined payoff

The official COMBOFLEX class certification dated December 3, 2026, Appendix A, specifies component settlement fractions in [0,1], discards the lowest m values, multiplies the highest k=n−m without intermediate rounding, then floors once to $0.0001. It explicitly permits early YES after k settled ones and early NO after m+1 settled zeros. A separate paragraph permits last-traded/fair-price settlement following the death of a primary-subject natural person. Settlement is normally due by the day after expiration, subject to outcome review. These are distinct branches, not one universal polynomial. [COMBOFLEX filing, Appendix A](https://www.cftc.gov/filings/ptc/ptc12032662119.pdf).

Write, for the normal calculation branch,

\[
f_k(y)=\prod_{i=1}^{k}y_{[i]},\qquad
g_{k,\delta}(y)=\delta\left\lfloor f_k(y)/\delta\right\rfloor,
\]

where \(y_{[1]}\ge\cdots\ge y_{[n]}\) and \(\delta=1/10000\). Mathematical statements below also allow \(\delta=1/M\) for any positive integer M. On binary inputs, both functions equal \(C_k(y)=1\{\sum_i y_i\ge k\}\). We assume \(1\le k\le n\); the empty product k=0 is identically one and needs its own case.

FOOTBALLSTATS is a different rule: binary conjunction; a fair-price branch when a component is nonbinary; and a product fallback if the exchange does not make the specified fair-price determination. Its immediate-NO provision and settlement timetable are also separate facts. It cannot be silently substituted for COMBOFLEX. [FOOTBALLSTATS rules](https://kalshi-public-docs.s3.amazonaws.com/contract_terms/FOOTBALLSTATS.pdf).

All claims about either normal formula below are conditional on that formula governing. A full source-compatible state space must also contain every applicable exceptional branch and its source evidence.

## 2. Integer replication of a binary threshold

Let \(Y\in\{0,1\}^n\), \(1\le k\le n\), and

\[
e_j(Y)=\sum_{A\subseteq[n],\ |A|=j}\prod_{i\in A}Y_i.
\]

Then

\[
\boxed{C_k(Y)=\sum_{j=k}^{n}(-1)^{j-k}{j-1\choose k-1}e_j(Y).}
\tag{2.1}
\]

Proof. If the state has s successes, exactly \({s\choose j}\) of the j-fold products equal one. Thus it suffices to prove

\[
F(s,k)=\sum_{j=k}^{s}(-1)^{j-k}{j-1\choose k-1}{s\choose j}
=1\{s\ge k\}.
\]

For s<k the sum is empty. At s=k its sole term is one. For s>k, Pascal's identity gives

\[
F(s,k)-F(s-1,k)
=\sum_{j=k}^{s}(-1)^{j-k}{j-1\choose k-1}{s-1\choose j-1}.
\]

Use

\[
{j-1\choose k-1}{s-1\choose j-1}
={s-1\choose k-1}{s-k\choose j-k}
\]

to obtain \({s-1\choose k-1}(1-1)^{s-k}=0\). The induction proves the identity. No probability law or independence assumption occurs. The accompanying Lean module proves the same finite identity for every natural hit count and positive threshold, with out-of-range binomial coefficients automatically zero.

There are three practical qualifications. The products must denote the actual source-defined joint payouts, including governing contingencies. The algebra does not supply executable prices, credit, fee treatment, available depth or simultaneous fills. And an expanded portfolio has \(\sum_{j=k}^n{n\choose j}\) terms, which can be exponential in n. For fixed permitted-miss count m=n−k, that count is \(\sum_{r=0}^{m}{n\choose r}\), polynomial in n for fixed m, not uniformly small in both n and m.

The identity is a classical binomial-inversion/inclusion-exclusion identity. Its useful contribution here is a source-bound implementation and certificate, not a new identity in probability theory.

## 3. Sharp binary bounds from single-leg means

Let \(p_i=E[Y_i]\), sort \(p_{(1)}\le\cdots\le p_{(n)}\), and allow every joint Bernoulli law having those marginals. Define

\[
U_k(p)=\min\left\{1,\min_{0\le r<k}
\frac{\sum_{i=1}^{n-r}p_{(i)}}{k-r}\right\}.
\tag{3.1}
\]

Then

\[
\boxed{\sup E[C_k(Y)]=U_k(p),\qquad
\inf E[C_k(Y)]=1-U_{n-k+1}(1-p).}
\tag{3.2}
\]

The entries in the second U are sorted in their own increasing order. Equivalently the lower bound is

\[
\max\left\{0,\max_{0\le r\le n-k}
\left(1-\frac{\sum_{i=r+1}^{n}(1-p_{(i)})}{n-k+1-r}\right)\right\}.
\]

### 3.1 Pointwise hedge

For any subset S of n−r legs, with r<k,

\[
C_k(Y)\le \frac{1}{k-r}\sum_{i\in S}Y_i.
\tag{3.3}
\]

If C=0 the right side is nonnegative. If C=1, at most r successes lie outside S, so at least k−r lie inside. Taking expectation and choosing the cheapest subset gives (3.1). Applying the same argument to failures proves the lower bound.

### 3.2 Why the bound is sharp

We first prove a finite coupling lemma. If \(a\in[0,1]^N\) and \(\sum a_i=h\) is an integer, there is a distribution on h-element subsets whose inclusion marginals are a. If a is binary, use its one support point. Otherwise it has at least two fractional coordinates: one fractional coordinate alone cannot sum with integers to the integer h. For fractional coordinates i,j, let

\[
\epsilon_+=\min(1-a_i,a_j),\quad
\epsilon_-=\min(a_i,1-a_j),
\]

and \(a^\pm=a\pm\epsilon_\pm(e_i-e_j)\). Both remain in the unit cube with sum h, and each has fewer fractional coordinates. Moreover

\[
a=\frac{\epsilon_-}{\epsilon_++\epsilon_-}a^+
+\frac{\epsilon_+}{\epsilon_++\epsilon_-}a^-.
\]

Induction gives the required distribution. This proves the relevant hypersimplex fact rather than merely naming it.

Now let q=U_k(p).

If q=0, some n−r smallest marginals have sum zero with r<k. At most r legs have positive marginal, so the threshold event is impossible under every coupling.

If q=1, \(\sum p_i\ge k\). Choose \(a_i\le p_i\) with \(\sum a_i=k\), use the lemma to get exactly k successes with marginals a, and then add extra successes. Conditional on leg i initially being zero, turn it on with probability \((p_i-a_i)/(1-a_i)\); a_i=1 needs no change. The resulting marginals are p and every state has at least k successes.

Suppose 0<q<1. Choose a minimizing r in (3.1), put N=n−r and h=k−r. We claim

\[
p_{(N)}\le q\le p_{(N+1)}
\tag{3.4}
\]

where the right inequality is absent for r=0. If the largest included marginal exceeded q and h>1, removing it would reduce \(\sum_{i\le N}p_{(i)}/h\), contradicting minimality. If h=1, no nonnegative summand can exceed their sum q. If the smallest excluded marginal were below q, including it would again reduce the ratio. This proves (3.4).

Construct an event A of probability q. On A, set the r largest-marginal legs to one. For the remaining N legs use the coupling lemma with marginals \(a_i=p_{(i)}/q\), which lie in [0,1] and sum h. Exactly k legs then succeed. On the complement of A, set the N smaller legs to zero and give each of the r larger legs marginal \((p_i-q)/(1-q)\), by any coupling. At most r<k succeed there. The unconditional marginals are precisely p, and \(P(C_k=1)=P(A)=q\).

Apply this construction to the failure variables to attain the lower endpoint. Mixtures of the two extremal laws attain every intermediate value. The interval is therefore the exact feasible interval over arbitrary dependence, not merely a collection of safe inequalities.

Sorting costs O(n log n); prefix sums and testing the ratios cost O(n). This is an arithmetic-operation bound, not a latency measurement. The sharp probability bound is due to Rüger (1978), with a simpler proof by Morgenstern (1980). The modern formula is also displayed in Padmanabhan and Natarajan (2021). [Rüger](https://link.springer.com/article/10.1007/BF02204362), [Morgenstern](https://link.springer.com/article/10.1007/BF01893608), [explicit formula in Tree Bounds](https://pubsonline.informs.org/doi/pdf/10.1287/ijoo.2019.0038).

When p denotes prices rather than probability means, the probability interpretation requires a common positive normalized pricing functional. With bid/ask spreads and fees, (3.3) is still a payoff hedge, but its acquisition cost must be computed from executable sides, depth, fees and funding. One cannot label the midpoint vector a physical probability law.

## 4. What survives for graded top-k products

### 4.1 The sharp upper expectation bound survives, including final flooring

Let y be any point of [0,1]^n. Take the k retained factors T and any set S of n−r coordinates, r<k. The intersection T∩S has at least k−r elements. Because all factors lie in [0,1], \(f_k(y)\le y_i\) for every i in T. Hence

\[
(k-r)f_k(y)\le\sum_{i\in T\cap S}y_i\le\sum_{i\in S}y_i.
\]

Thus the very same linear superhedges dominate f and also g≤f. For every [0,1]-valued joint law with means p,

\[
E[g_{k,1/M}(Y)]\le E[f_k(Y)]\le U_k(p).
\]

The binary extremal law from Section 3 is admissible in this larger domain, and flooring by 1/M leaves zero and one unchanged. It attains U for both functions. Consequently U is the exact upper mean bound, and equivalently the concave envelope, for the unrounded and rounded graded payoff. This proves the upper-envelope claim without depending on a numerical search. Separate convexity gives another proof: f is the maximum of the k-subset products, hence separately convex; successively replacing each coordinate by a conditional Bernoulli variable with that coordinate as its mean can only increase expected f.

### 4.2 The binary identity and binary lower bound do not survive

For n=3,k=2 and y=(1/2,1/2,1/2), the actual top-two product is 1/4, while \(e_2-2e_3=1/2\). Even the deterministic threshold of the sum would be zero. These are three different functions.

For n=4,k=2 and the same deterministic half-valued coordinates, the binary complementary bound gives 1/3 while the actual graded product is 1/4. The upper proof survives because it uses coordinate domination; the complementary lower proof relied on binary failure counts.

### 4.3 The hypersimplex/McCormick subhedge is valid, but is not the convex envelope

For \(w\in[0,1]^n\) with \(\sum w_i=k\),

\[
\boxed{f_k(y)\ge w\cdot y-(k-1).}
\tag{4.1}
\]

To prove it, let T be the k largest coordinates and let c be the kth largest. Then

\[
\sum_{i\notin T}w_i y_i\le c\sum_{i\notin T}w_i
=c\sum_{i\in T}(1-w_i)
\le\sum_{i\in T}(1-w_i)y_i.
\]

Therefore \(w\cdot y\le\sum_{i\in T}y_i\). For numbers x_i in [0,1],

\[
\prod_{i=1}^{k}x_i\ge 1-\sum_{i=1}^{k}(1-x_i)
=\sum_i x_i-(k-1).
\]

One induction proves the last step: if P is the previous product, then \(xP\ge x+P-1\), since \((1-x)(1-P)\ge0\). Combining the inequalities proves (4.1). At the level of means, the best bound *within this family* selects the k largest p_i, and can be clipped below at zero. Flooring gives the safe bound \(g\ge\max\{0,w\cdot y-(k-1)-\delta\}\).

But this family is not the complete set of affine minorants. For n=3,k=2, sort a≥b≥c and fix t∈[2/3,1]. The stronger family

\[
h_t(y)=\frac{2t}{3}(a+b+c)-t^2\le ab=f_2(y)
\tag{4.2}
\]

holds globally. Set λ=2t/3. To minimize \(ab-\lambda(a+b+c)+t^2\), first set c=b, since λ≥0. With b fixed, the expression is affine in a∈[b,1], so it suffices to check the endpoints. At a=b it is \((b-t)^2\). At a=1 it is

\[
(1-b)t(t-2/3)+b(1-t)^2\ge0.
\]

At means (0.7,0.7,0.7), (4.2) with t=0.7 gives 0.49, attained by the deterministic vector, while the proposed McCormick optimum is 0.4. Therefore the proposed claim of exactness is false by a nine-cent gap, not a rounding technicality. The Lean module proves the whole tangent family and the counterexample.

### 4.4 Additional elementary-symmetric bounds

For \(e_k(y)=\sum_{|A|=k}\prod_{i\in A}y_i\), each summand is no greater than f_k and one summand equals f_k. Thus

\[
\frac{e_k(y)}{{n\choose k}}\le f_k(y)\le\min\{1,e_k(y)\}.
\tag{4.3}
\]

The usual positive elementary-symmetric recurrence computes e_k in O(nk) arithmetic operations and O(k) memory. These bounds require the appropriate joint moments when expectations are taken; replacing e_k(Y) by e_k(EY) would reintroduce an independence error. If bounds are used on a rounded payoff, apply the monotone floor to their pointwise values, or conservatively subtract δ from a lower bound. Any claim to trade the e_k terms must again bind each term to an actual native payout.

## 5. The exact fixed-total minimum and the sharp diagonal lower envelope

For p coordinates, 1≤k≤p and S∈[0,p], define

\[
\Phi_{p,k}(S)=\min_{0\le q<k}
\left(\frac{\max\{S-q,0\}}{p-q}\right)^{k-q}.
\]

Then

\[
\boxed{\min_{y\in[0,1]^p,\ \sum y_i=S} f_k(y)=\Phi_{p,k}(S).}
\tag{5.1}
\]

Proof. For S≤k−1 distribute total S over at most k−1 coordinates, giving product zero; the displayed minimum is also zero. Suppose S>k−1 and sort y decreasingly. On the compact ordered slice, the kth coordinate is bounded away from zero: \(y_k\ge (S-k+1)/(p-k+1)>0\). Hence \(\log f_k=\sum_{i=1}^k\log y_i\) is a continuous concave function there and has a minimum at a vertex.

Every vertex of the ordered slice consists of q ones, one common fractional block of length r−q, and p−r zeros. Indeed, if two distinct strictly interior levels occur, perturb their two blocks in opposite directions, preserving the sum and order for a sufficiently small perturbation. This writes the point as a strict midpoint, so it is not a vertex. Conversely, a point with just one fractional block is uniquely fixed by its active equalities and its sum. Its fractional value is (S−q)/(r−q).

If q≥k the product is one. Otherwise q<k and r≥k, and the product is \(((S-q)/(r-q))^{k-q}\). For fixed q this is minimized by taking r=p. Every resulting candidate is feasible because S>k−1≥q and S≤p. The vertex with no trailing zeros has q ones and all other coordinates equal, giving exactly (5.1). This also explains *why* an exhaustive search suggests those shapes.

Let H be the greatest convex minorant of Φ on [0,p]. For any joint law with every mean equal to t,

\[
E[f_k(Y)]\ge E[\Phi(\sum Y_i)]\ge H(pt).
\]

This is sharp. For each total S, take a minimizing vector from (5.1), and randomize its labels uniformly. Every coordinate then has mean S/p and its payout is Φ(S). A convex-envelope point in one dimension is a mixture of at most two such totals. Mixing the two corresponding permutation laws gives every marginal t and expected payout H(pt). Continuity and compactness of the unrounded problem ensure attainment. For nonuniform means this remains a valid bound depending on their sum, but the permutation construction does not in general recover those individual means, so sharpness has not been established there.

For p=3,k=2 the result simplifies to the exact diagonal lower bound

\[
\inf E[f_2(Y)]=
\begin{cases}
0,&0\le t\le1/3,\\
\frac49(3t-1),&1/3\le t\le2/3,\\
t^2,&2/3\le t\le1.
\end{cases}
\tag{5.2}
\]

For the lower proof, use nonnegativity, the tangent (4.2) at t=2/3, and the tangent at the actual t, respectively. For attainment below 1/3, put mass t on each singleton-success vector and 1−3t on zero. In the middle, mix the uniform singleton law with the deterministic vector (2/3,2/3,2/3), giving the latter mass 3t−1. Above 2/3, use the deterministic vector (t,t,t). This proves 2/9 at t=1/2 and 0.49 at t=0.7 exactly.

### 5.1 Flooring changes the infimum at means (0.7,0.7,0.7)

For three graded coordinates ranging over the full unit cube, k=2 and means all equal to t=0.7, the normal formula with final flooring instead has

\[
\boxed{\inf_{P:\,E_PY_i=0.7}E_P[g_{2,\delta}(Y)]=0.49-\delta,
\qquad\delta\in\{0.01,\,0.0001\}.}
\tag{5.3}
\]

Neither infimum is attained. The first quantum is the illustrative M=100 example, giving 0.48. The actual COMBOFLEX normal-form quantum is 0.0001, giving 0.4899. These values concern the full graded-box moment problem; source restrictions or exceptional settlement branches require their own domains and payouts.

For the lower bound, flooring satisfies the strict pointwise inequality \(g_{2,\delta}>f_2-\delta\). The tangent (4.2) at t=0.7 gives

\[
g_{2,\delta}(y)>\frac7{15}\sum_i y_i-\frac{49}{100}-\delta.
\]

Every law with the specified means therefore has expected payoff strictly greater than 0.49−δ. Strictness survives expectation because the measurable difference is positive at every point: the sets on which it exceeds 1/j, for positive integers j, cover the probability space, so at least one has positive probability. This proves the lower bound and rules out attainment.

For sharpness, choose \(0<\epsilon<\delta/(2t)\) and give \((t-\epsilon,t-\epsilon,t-\epsilon)\) probability \(1-\alpha_\epsilon\) and (1,1,1) probability \(\alpha_\epsilon=\epsilon/(1-t+\epsilon)\). Each mean is exactly t. Since t²=0.49 is an integer multiple of either quantum and \(t^2-\delta<(t-\epsilon)^2<t^2\), the first point pays t²−δ and the second pays one. Hence

\[
E[g_{2,\delta}(Y)]
=t^2-\delta+\alpha_\epsilon(1-t^2+\delta)
\longrightarrow t^2-\delta
\quad\text{as }\epsilon\downarrow0.
\]

The unrounded value 0.49 is attained by a deterministic vector; the floored infimum is lower by one quantum and is approached by this two-point sequence.

## 6. Exact affine certificates for mixed binary/graded, finally floored payouts

This is an exact oracle for continuous affine subhedges with nonnegative slopes. Its infimum need not be attained because final flooring has upward jumps. Section 6.5 proves that reducing the face forced by the means first turns this oracle into the exact dual description of the full mixed-box moment value, including boundary means. It does not imply primal attainment.

On the full mixed box, nonnegative slopes lose no best affine minorant. If a valid affine function has negative coefficients, replace those coefficients by zero without changing its intercept. Its new value at y equals the old value at the vector obtained by zeroing those coordinates. The old function is bounded by the payoff at that smaller vector, which is bounded by the payoff at y because the payoff is coordinatewise increasing. The new minorant dominates the old one. This argument requires the mixed box to contain those lowered vectors; extra source constraints need a separate argument.

Partition the n coordinates into b binary and g graded coordinates. Let all weights w_i≥0. Sort weights decreasingly *within* each class. Let B_r be the sum of the r largest binary weights, W_q the sum of the q largest graded weights, and S_q the sum of the remaining graded weights. Write B_0=W_0=0. The best intercept for this slope is

\[
\beta_*(w)=\inf_{y\in\{0,1\}^b\times[0,1]^g}
\{g_{k,\delta}(y)-w\cdot y\}.
\tag{6.1}
\]

Here δ=1/M, and β denotes an intercept, not the settlement quantum.

### 6.1 The graded sublevel support function

For g graded coordinates, 1≤h≤g, and u∈[0,1],

\[
\boxed{\max_{x\in[0,1]^g,\ f_h(x)\le u}w\cdot x
=\max_{0\le q<h}\{W_q+S_q u^{1/(h-q)}\}.}
\tag{6.2}
\]

Proof. Rearrangement aligns the largest coordinates with the largest weights. With the first h sorted coordinates fixed, increase every remaining coordinate to x_h, which preserves the top-h product and cannot decrease the objective. Thus the objective becomes \(\sum_{i<h}w_i x_i+(\sum_{i\ge h}w_i)x_h\).

For 0<u<1, a maximizer can be chosen with product exactly u: if the product is smaller, move the vector continuously towards the all-ones vector until the product reaches u, never decreasing the objective. Put v_i=−log x_i. The constraints are

\[
0\le v_1\le\cdots\le v_h,\qquad\sum_{i=1}^h v_i=-\log u=L.
\]

This is a simplex. To see its vertices explicitly, set d_1=v_1 and d_j=v_j−v_{j-1} for j≥2. Then d_j≥0 and \(\sum_{j=1}^h(h-j+1)d_j=L\). Its vertices have one nonzero d_j, so q coordinates v_i are zero and all remaining h−q equal L/(h−q). The objective is a nonnegative weighted sum of exp(−v_i), hence convex, and its maximum over the simplex occurs at a vertex. Transforming back gives q ones and all remaining graded values \(u^{1/(h-q)}\), with objective (6.2). At u=0, at most h−1 coordinates may be positive, and the maximum is W_{h−1}; the same formula gives this value. At u=1, all ones give the sum of weights, again matching (6.2).

### 6.2 Binary strata and settlement bins

Fix r binary ones, optimally assigned to the largest binary weights. Binary zeros are zero; they do not inherit the common fractional graded level.

If r<k and h=k−r>g, even all graded coordinates equal to one cannot reach k positive factors. The payoff is identically zero, so this stratum contributes

\[
-B_r-S_0.
\tag{6.3}
\]

If r<k and 1≤h≤g, the remaining payoff is the top-h graded product. In settlement bin j, 0≤j<M, the rounded payout is jδ and the unrounded product is in [jδ,(j+1)δ). By (6.2), the supremum of the weighted coordinate sum in that bin is

\[
B_r+\max_{0\le q<h}
\{W_q+S_q((j+1)\delta)^{1/(h-q)}\}.
\]

The upper endpoint is approached from below by lowering the common graded level. Thus it contributes the exact infimum

\[
j\delta-B_r-W_q-S_q((j+1)\delta)^{1/(h-q)}
\tag{6.4}
\]

for every valid r,q,j. Finally include the all-ones value

\[
1-\sum_i w_i.
\tag{6.5}
\]

Any stratum with r≥k has payout one, and nonnegative weights make the all-ones point dominate its weighted sum. Every other point belongs to a stratum and bin covered above. Therefore β_* is the minimum of (6.3), all values (6.4), and (6.5). This establishes both necessity and sufficiency, including the previously omitted binary-zero case.

### 6.3 Exact rational-power checking

To certify an intercept β against branch (6.4), set

\[
A=j\delta-B_r-W_q-\beta,\qquad d=h-q.
\]

The branch condition is equivalent to the pair

\[
\boxed{A\ge0,\qquad A^d\ge S_q^d(j+1)\delta.}
\tag{6.6}
\]

All quantities in (6.6) are rational when inputs are rational. The equivalence follows because x↦x^d is increasing on nonnegative reals. Omitting A≥0 is unsound for even d: a negative number can have a large positive even power. A complete certificate must also check (6.3) and (6.5), validate the two class partitions and their weight order, and use the actual source quantum. No floating root is necessary in the verifier. Exact arithmetic bit cost still matters.

For a fixed slope vector, sorting and prefix sums are O(n log n). The simple enumeration costs O(M times the sum of h over the active binary strata), at most O(Mbk) when b>0, or O(Mk) in the all-graded case; integer powering introduces its own bit complexity. This is not the O(n log n) upper-envelope algorithm.

### 6.4 The supplied numerical examples

Take n=3,k=2, δ=1/100, and all three weights equal to 1/2. With two binary legs and one graded leg, the best intercept is exactly −0.505. The zero-payoff stratum r=0 contributes −0.5. At r=1, h=1, the jth-bin expression is \(0.005j-0.505\), minimized at j=0. The all-ones point contributes −0.5. The infimum is approached with one binary one, one binary zero and graded value increasing to 0.01 from below; it is not attained there.

With all three legs graded, q=1 contributes −0.51 in every bin. For q=0 the expression is

\[
\frac j{100}-\frac32\sqrt{\frac{j+1}{100}}.
\]

Its minimum is at j=55, giving

\[
\boxed{\beta_* = \frac{11}{20}-\frac{3\sqrt{14}}{10}
\simeq-0.572497216032182.}
\]

Indeed the successive difference has the sign of
\(\sqrt{(j+1)/100}+\sqrt{(j+2)/100}-3/2\), which changes between the pairs (0.55,0.56) and (0.56,0.57). The inequalities follow by squaring positive quantities. Therefore −0.5725 is valid but slightly conservative, the optimum of a continuous-bin relaxation, not the exact discrete-quantum oracle.

### 6.5 Exact moment values: reduce the mean's face before taking affine duals

Final flooring is not lower semicontinuous: approaching a grid boundary from below loses one quantum. For one graded coordinate with mean exactly one, every admissible law is concentrated at one and pays one. But every continuous affine minorant of \(\delta\lfloor x/\delta\rfloor\) has value at one at most 1−δ, by taking x↑1. Thus the closed convex biconjugate over the original full interval does not give the correct moment value at that boundary. There is an exact repair: restrict to the face forced by the means *first*.

Here is the general theorem behind the repair. Let \(D=\{0,1\}^b\times[0,1]^g\), let f be bounded and measurable on D, and write

\[
V(p)=\inf_{P:\,E_PY=p}E_Pf(Y),\qquad p\in[0,1]^{b+g}.
\tag{6.7}
\]

Every p is feasible: an independent Bernoulli law with those means uses only cube vertices, all of which belong to D. If L≤f≤U, then L≤V≤U. Mixtures of laws show convexity. More explicitly, take laws with means p and q and values within ε of their respective infima. Their λ-mixture has mean λp+(1−λ)q and value at most λV(p)+(1−λ)V(q)+ε. Let ε decrease to zero. No optimizer or lower semicontinuity of f is needed.

Finite support loses no infimum at an interior mean. To prove this without an attainment assumption, fix a law P with mean p, where \(\rho=\min_i\{p_i,1-p_i\}>0\). For small η>0, partition the bounded range of the vector \((y,f(y))\) into finitely many boxes of side η². Replace each positive-mass box by one representative in D with that box's probability. The resulting finite law \(P_\eta\) has mean \(p_\eta\) with \(\|p_\eta-p\|_\infty\le\eta^2\) and an f-expectation within η² of P's. Define

\[
q_\eta=\frac{p-(1-\eta)p_\eta}{\eta}
=p+\frac{1-\eta}{\eta}(p-p_\eta).
\]

For η<ρ, q_η lies in the cube. Choose a finite cube-vertex law Q_η with mean q_η. Then \((1-\eta)P_\eta+\eta Q_\eta\) has mean *exactly* p, finite support, and an f-expectation within \(\eta^2+(U-L)\eta\) of P's. Letting η decrease proves the assertion. This is a mathematical approximation construction, not a claim that enumerating all vertices is the desired computational implementation.

At every interior p, the finite convex function V has a global supporting affine plane h with h(p)=V(p) and h(q)≤V(q) for all q in the cube. The hypotheses can be checked directly. Boundedness and convexity imply continuity on the cube's interior: extend a short line segment from p to the boundary of a small cube around p, and apply the convexity inequality in both directions to bound the change in V by a constant times the segment length. Therefore (p,V(p)) is a boundary point of the closed convex epigraph closure. The finite-dimensional supporting-hyperplane theorem supplies a nonzero normal (a,s) with

\[
a\cdot(q-p)+s(t-V(p))\ge0\qquad(t\ge V(q)).
\]

Since t is unbounded above, s≥0. If s=0, the normal a would support the cube at its interior point p; varying q in a small ball around p forces a=0, a contradiction. Thus s>0, and \(h(q)=V(p)-(a/s)\cdot(q-p)\) is the required global affine support.

A Dirac law at an allowed point y proves \(V(y)\le f(y)\). Hence h≤V≤f on D. Conversely, any affine h≤f on D satisfies \(h(p)\le E_Pf\) under every law of mean p. These two inequalities prove

\[
\boxed{V(p)=\sup\{\beta+w\cdot p:\ \beta+w\cdot y\le f(y)\ \forall y\in D\}}
\quad\text{for interior }p.
\tag{6.8}
\]

The affine supremum is attained by a supporting plane, although the primal infimum over laws may fail to be attained. For the coordinatewise increasing top-k/floor payoff, the earlier negative-slope elimination shows that an optimal affine minorant can be chosen with w≥0. Thus the exact oracle in Sections 6.1–6.3 supplies the correct dual feasible set.

Now let p lie on the cube's boundary. Because 0≤Y_i≤1, a mean p_i=0 forces Y_i=0 almost surely, and p_i=1 forces Y_i=1 almost surely. Remove all such forced coordinates and restrict f to that face. A zero-dimensional face is a single allowed point, whose value is simply f at that point. Otherwise every remaining marginal lies strictly between zero and one, so the residual mean lies in the relative interior of the residual mixed box. Apply (6.8) there. This also extends the finite-support approximation statement to all means, after restricting to their forced face.

For top-k settlement the face reduction is explicit. If o coordinates are forced to one, replace k by k′=k−o and remove those coordinates. Remove forced zeros as well. If k′≤0 the normal payoff is identically one. If k′ exceeds the number of remaining coordinates, the normal payoff is identically zero. Otherwise the residual payoff is exactly the top-k′ product of the remaining coordinates, with the same final quantum. The mixed oracle applies to this residual problem. In the one-variable boundary example, the reduced problem is the constant-one payoff, correctly recovering V(1)=1 instead of the unrestricted full-domain affine value 1−δ.

Finally, the rational checker can approximate this exact value arbitrarily closely. Given a valid real affine minorant (β,w), approximate its nonnegative slopes by rational nonnegative w_j and choose a rational intercept \(\beta_j\le\beta-\|w_j-w\|_1\) tending to β. Since every coordinate lies in [0,1], the resulting rational affine function remains below the original one. Its value at p converges to the real value. Exact rational certificates therefore suffice for arbitrarily accurate value bounds, without implying that an irrational optimum has a finite rational representation.

The result is exact for the specified mixed-box moment problem after face reduction. Additional hard joint constraints, exceptional native payout branches or further restrictions on admissible laws change that problem and must be represented separately. In particular, a mean-one fact inside a pricing or calibrated-law model is not permission to delete a source-possible state from an independent hard-solvency check.

## 7. The positive truncated recurrence and its exact assumptions

If, conditional on a factor X=x, the binary variables Y_1,...,Y_n are *mutually conditionally independent*, with \(p_i(x)=P(Y_i=1\mid X=x)\), the conditional generating function of the miss count is

\[
G_x(z)=\prod_i[p_i(x)+(1-p_i(x))z].
\]

Let a_j be the coefficient of z^j. Multiplication by the next factor gives

\[
a'_0=p_i a_0,\qquad a'_j=p_i a_j+(1-p_i)a_{j-1},\quad1\le j\le m.
\tag{7.1}
\]

Initialize a_0=1 and a_j=0 for j>0. Induction on the number of legs proves that a_j is the conditional probability of exactly j misses. Therefore \(P(C_{n-m}=1\mid X=x)=\sum_{j=0}^m a_j\). Because all exponents are nonnegative, a discarded coefficient of degree greater than m can never contribute to a coefficient at most m in a later multiplication. This proves exact truncation. The Lean module verifies the coefficient update and truncation invariant algebraically; the probability interpretation additionally uses the stated conditional-independence hypothesis.

The implementation uses descending j in place, or separate old/new arrays. Its arithmetic count is O(n(m+1)), memory O(m+1). For n=15,m=2, the direct recurrence with unreachable states skipped has 42 nonzero carry terms and 29 nonzero shift terms, hence 71 multiplications and 27 coefficient additions. Initializing the first row directly removes two unit multiplications: 69 multiplications and 27 coefficient additions, plus two additions for the final sum and 15 subtractions if 1−p_i is formed. Other implementations can trade operations, including affine/FMA updates or an odds representation with divisions and special handling at p_i=0. None of these counts proves a nanosecond latency claim.

This is a standard Poisson-binomial recurrence. Chen and Liu (1997) describe the same positive elementary-symmetric recursion and its O(nm) arithmetic scaling, with older antecedents. [Primary paper](https://www3.stat.sinica.edu.tw/statistica/oldpdf/A7n44.pdf).

Without conditional independence, conditional marginals do not determine the answer. For two half-probability legs and a two-success conjunction, perfect positive dependence gives probability 1/2, independence gives 1/4, and mutual exclusion gives zero. If one conditions an independent model on an additional hard relation, conditional independence usually disappears. Pairwise conditional independence is also insufficient for a higher-order threshold.

The result must then be integrated over the actual factor law. A finite factor law can be summed exactly. A finite quadrature rule for a continuous factor law is generally approximate and needs an integration-error bound; 64 nodes is a numerical choice, not an exactness theorem. Exact rational operations also have growing bit cost. And this Bernoulli recurrence does not price graded top-k settlement from the component means: the deterministic half-valued example already disproves that extension.

## 8. Coupled laws: polynomial sum-product is exact, treewidth is still exponential

For a binary factor graph, write its nonnegative unnormalized weight as

\[
W(y)=\prod_a\psi_a(y_{A_a}),\qquad Z=\sum_y W(y)>0.
\]

Attach each variable's miss marker exactly once and define

\[
P(z)=\sum_y W(y)z^{\sum_i(1-y_i)}.
\]

Perform variable elimination with addition and truncated polynomial multiplication in the semiring of degree-at-most-m coefficient vectors. Expanding the elimination expression by distributivity shows that every complete assignment contributes exactly its weight times its miss monomial. Nonnegative exponents make truncation commute with all subsequent additions and products for degrees ≤m. Thus the retained coefficients are the exact unnormalized low-miss weights, for arbitrary dependence represented by the factors. This does not require an independence approximation.

The denominator must be preserved independently. Evaluating the *truncated* polynomial at z=1 discards the high-miss weight and is not the normalizer. A convenient exact construction uses the product semiring

\[
\mathbb R_{\ge0}\ \times\ \mathbb R_{\ge0}[z]_{\le m},
\]

with componentwise addition and multiplication, the second product truncated. Each original factor enters both components; each miss marker enters as (1,z) or (1,1). The resulting pair is (Z, truncated P). Divide the retained coefficient sum by Z only at the end. For a simple counterexample to the missing-normalizer shortcut, one half-probability binary leg with m=0 has retained mass 1/2, not one; renormalizing only the retained mass would always report success.

For binary variables, an elimination order of induced width w and B bags/factor operations has a conventional dense-table bound

\[
O\bigl(B\,2^{w+1}(m+1)^2\bigr)
\]

arithmetic operations when polynomial products use direct convolution. Memory depends on the active tables, typically O(2^w(m+1)) per message. Precise factor arities and the elimination schedule can change constants and B. The dependence on 2^w is unavoidable in this generic representation. A factor encoding a broad hard constraint may increase w. Loopy belief propagation is not exact variable elimination. Approximate tree-reweighted or separator relaxations require their own valid bounds; this algebra does not certify them automatically.

The distributive-law calculation is classical. Aji and McEliece's generalized distributive law is a primary reference for semiring message passing, and Dechter's bucket-elimination paper establishes the induced-width complexity. [Aji and McEliece, author repository](https://authors.library.caltech.edu/records/sw1pm-bwj40), [Dechter, author PDF](https://ics.uci.edu/~csp/r76A.pdf). The domain-specific task is to bind each factor and counting marker to its native event identity and to return a checked normalizer and approximation certificate where appropriate.

## 9. Early resolution is not immediate usable cash

Within the binary normal branch, after m+1 final zeros, at most n−(m+1)=k−1 positive factors can remain, so the threshold and the graded top-k product are zero under every completion. Likewise k final ones force a unit top-k product. These are pointwise logical facts, and the COMBOFLEX early-resolution clauses align with them.

Define three times separately: the first time final evidence makes the normal-branch payoff unavoidable, the exchange's determination time, and the first custody/account state in which any released funds are actually available. Under a model with irreversible evidence and no applicable override, the first cannot follow a correct determination, and available settlement funds do not precede the corresponding usable account transition. But those order relations themselves need the source and lifecycle assumptions; a source amendment or exceptional settlement branch can invalidate a previously presumed impossibility.

The stopping-time expression for first m+1 final misses describes the normal payoff collapse. It does not supply a collateral-release timestamp. No fixed 3–5 times turnover gain follows. If all legs settle together, the gain is zero; if the decisive miss comes last, it is also zero; outcome review can further delay cash. An early-close trading policy needs an executable bid or RFQ fill and account posting evidence, not only a proof that the eventual payout is zero.

## 10. Fair-price envelopes

Suppose E is the precisely source-defined exceptional event, the payoff equals c∈[0,1] on its complement, and every permitted exceptional settlement lies in [0,1]. Then pointwise

\[
c\,1_{E^c}\le Z\le c\,1_{E^c}+1_E,
\]

so for any fixed law P,

\[
E_P[c1_{E^c}]\le E_P[Z]\le E_P[c1_{E^c}]+P(E).
\tag{10.1}
\]

This is immediate from nonnegative expectation and is formalized for finite laws in the Lean module. It is *sharp* only under the additional assumption that the ambiguity set permits the two endpoint selectors Z=0 and Z=1 throughout E, with the normal branch fixed. If actual fair-price rules constrain the choice using previous prices or other market information, (10.1) remains a safe outer envelope but the endpoint selectors may not be source-compatible. A fallback product and a discretionary determination must not be collapsed into an unconstrained scalar.

With a joint law set K, the outer lower and upper values are respectively \(\inf_{P\in K}E_P[c1_{E^c}]\) and \(\sup_{P\in K}(E_P[c1_{E^c}]+P(E))\). Joint law and exceptional branch dependence matter. A pair of endpoint inequalities is not, without additional structure, a Choquet integral representation or an anytime-valid calibration statement.

## 11. Implementation boundary and verification scope

The code-ready primitives are: binary threshold integer coefficients; sorted marginal superhedges with extremal witnesses; a source-tagged top-k/final-floor evaluator; sorted weighted sublevel support values; the rational-power branch checker (6.6), including signs, zero strata and unit-payout endpoint; positive truncated coefficient updates; and paired scalar/polynomial elimination preserving the normalizer. None turns inferred market prices into a calibrated physical law. None permits a normal-form payout to replace a legally possible exceptional branch in hard solvency checks.

`ThresholdCombo.lean` contains general proofs of the integer hit-count identity, the one-factor polynomial recurrence, generic low-degree multiplication/addition invariants, the nonnegative-root/integer-power certificate equivalence, the finite-product McCormick inequality, the full three-variable tangent family, explicit graded counterexamples and finite-law expectation envelopes. The constructive sharpness, weighted-log-simplex oracle, fixed-total vertex proof, probability interpretations and source binding are rigorous mathematical arguments in this document; they are not claimed to be fully mechanized by that module.

`threshold_certificate.py` implements the exact rational-power oracle, including input validation, sign checks, zero strata and the unit-payout endpoint. Its controls include accepted mixed and all-graded certificates, explicit payoff violations for rejected mutations, the omitted-zero-stratum counterexample, the even-power sign counterexample, and 1,351 independently evaluated rational payoff states. The finite states are regression controls; completeness comes from Section 6, not their number.

The module is imported by `lean/SemArb.lean` and included in the complete filesystem and axiom audit. The rational reference checker is `tests/mathematics/check_threshold_certificate.py`.
