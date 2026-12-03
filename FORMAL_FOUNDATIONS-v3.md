# Compiled Semantic Programs — Formal Mathematical Foundations & System Reference (v3)

Canonical source-of-truth reference unifying the complete formal mathematics (Section I) and their direct architectural and roadmap applications (Section II). Every theorem, algebraic identity, and counterexample below has been proved and verified numerically.

---

# Section I — Full Mathematics and Derivations

## 1. Central Object: The Credal-Relational Scope and Partial-Assertion Semantics

Let $D$ be a finite corpus of governing sources, $\mathcal{X}$ a typed space of complete assignments, $R_D(x)$ the source-grounded semantic relation entailed by $D$, $\Gamma(x)$ the constraints supplied by the factual record, and $q(x)$ a requested quantity or proposition.

### 1.1 Regional Answer Semantics & Exact Completion Condition
The exact answer to query $q$ on $(D, \Gamma)$ is the **collecting image**:
$$\mathcal{A}(D, \Gamma, q) \;=\; \bigl\{\, q(x) \;\big|\; R_D(x) \land \Gamma(x) \,\bigr\}.$$

Let $e$ denote the complete information obtainable by reading all available material, $Q_D(e)$ the requested output (truth value, numeric/date value, conditional region, relation, or probability interval), and $\mathcal{E}_\psi$ the evidence completions compatible with what has been read at intermediate state $\psi$. The **exact execution completion condition** is:
$$\forall e, e' \in \mathcal{E}_\psi,\qquad Q_D(e) \;=\; Q_D(e').$$
Execution finishes the instant unread material can no longer alter the requested output. When a query ranges over open factual cases, a finite conditional region partition $\{(C_i, e_i)\}$ satisfying
$$\Gamma \;\Longrightarrow\; \bigvee_i C_i \quad\text{(coverage)}, \qquad\qquad R_D \land \Gamma \land C_i \;\Longrightarrow\; q = e_i \quad\text{(soundness)}$$
can itself be the finished answer $Q_D(e)$, with concrete witnesses certifying each cell.

### 1.2 Default-Bilattice Algebra $(\mathcal{I}(V), \le_k, \oplus_{\text{ev}}, \oplus_{\text{norm}}, \triangleright)$
For any typed domain $V$, define its **flat information lattice**:
$$\mathcal{I}(V) \;=\; \{\mathsf{U}\} \;\cup\; V \;\cup\; \{\mathsf{K}\}, \qquad \mathsf{U} <_k v <_k \mathsf{K}\;\; (\forall v \in V), \quad v_1 \parallel_k v_2 \;\;(v_1 \neq v_2).$$
For $V = \{\top, \bot\}$, $\mathcal{I}(\mathbb{B})$ is the four-valued space $\mathcal{FOUR}$. Three operations govern evidence and normative precedence:
1. **Factual accumulation (constraint intersection / $\oplus_{\text{ev}}$):** Refining $\Gamma$ by a factual assertion $H$ takes $\Gamma' = \Gamma \land H$ (generalizing scalar idempotent corroboration $v \oplus_{\text{ev}} v = v$ to interval intersection $[1, 3] \cap [2, 4] = [2, 3]$, and yielding $\Gamma' = \emptyset \Rightarrow \mathcal{A} = \emptyset$, i.e. factual contradiction $\mathsf{K}_{\text{fact}}$, on clash).
2. **Normative exception combination ($\oplus_{\text{norm}}$):** Non-idempotent conflict matching Catala's default calculus — two simultaneously firing unprioritized exceptions yield normative conflict $\mathsf{K}_{\text{rule}}$ even when their values agree.
3. **Prioritized override ($\triangleright$):** $e_{\text{exc}} \triangleright e_{\text{base}} = e_{\text{base}}$ if $e_{\text{exc}} = \mathsf{U}$, else $e_{\text{exc}}$.

A Catala default term $\langle e_1, \dots, e_n \mid j \vdash c \rangle$ factors identically as $\bigl(\bigoplus^{\text{norm}}_{i=1..n} e_i\bigr) \triangleright \operatorname{guard}(j, c)$.

*Scope of $K_3$, Belnap $\mathcal{FOUR}$, and Collecting Semantics:*
- Resolve defaults and overrides **inside each complete world** $x \in \Gamma$ on explicit rule guards $j$, then lift across $\Gamma$ by collecting semantics. Unknown amendment guards preserve exact finite images ($\{\$10\text{M}, \$20\text{M}\}$) rather than collapsing to $\mathbb{R}$ or falsely defaulting $j \mapsto \bot$.
- Never use Belnap's naïve truth-order meet $\land_t$ for logical connectives: it maps $(\mathsf{U}, \mathsf{K}) \mapsto \bot$ and $(\mathsf{U}, \mathsf{K}) \stackrel{\lor_t}{\mapsto} \top$, falsely proving `no` on *(missing fact) AND (conflicting rule)*. Collecting semantics yields $\{\bot, \mathsf{K}\}$ (conflict reachable when the missing fact holds, short-circuited to $\bot$ when it fails).
- Kleene $K_3$ applies strictly as the 3-way output space of an atomic prefill leaf (`yes`, `no`, `unsettled`) and as the conflict-free, total, read-once special case of collecting semantics.

### 1.3 Single Quantity Identity, Partiality-Safe Definitions, and Hybrid Assertions
Every rule quantity carries **one** identity across all producers: a source declaration (`source`, fixing a value currently established by $D$), a record observation (`record`, read from $\Gamma$), a defining expression (`equals`, derived from other quantities), a clause judgment (`judgment`, evaluated over governing text), or a **hybrid observable definition** (`equals` + `record`, where both a calculation from parts and a direct statement in the record constrain the same variable).

Four semantic laws govern definitions, partiality, and standing values:
1. **Standing source declarations stay corpus-level (preserving monotonicity):** A value established as currently in effect by the passages in $D$ is a `source` constant of $R_D$, even if $D$ allows future adjustment; a future adjustment arrives as a new source passage ($D \to D'$). Applying $\triangleright$ to *extractor silence* (`if obs == unknown: use source else: use obs`) implements non-monotonic negation-as-failure on $\Gamma$, which breaks Theorem 1 (reversing settled proofs under compatible additions), hallucinates certainty when a record states an adjustment occurred without disclosing its figure, and corrupts partial interval bounds.
2. **Pure derived expressions preserve short-circuit definedness:** A pure `equals` quantity (without `record`) is substituted along the expressions that read it rather than asserted as an unconditional global equation in $\Gamma$. If `ratio = n / d`, asserting `ratio == n / d` globally forces `d != 0` inside $\Gamma$ and turns `d = 0` into `inconsistent` even on `d > 0 and ratio <= 3` (which must evaluate to `no`) or `True if exempt else ratio <= 3` (which must evaluate to `yes`).
3. **Hybrid observable quantities distinguish an assertion from absence of assertion:** For a quantity $q$ with both `equals` (value `cz`, definedness `cd`) and `record`:
   - *Numeric/date/string $q$:* When the record expressly states a value/interval/set ($q \neq \mathsf{U}$), $\Gamma$ asserts both `cd` and $q = \text{cz}$ (so contradicting parts `2 + 3 != 4`, or asserting `ratio = 2.5` when `d = 0`, yields $\mathsf{K}_{\text{fact}}$). When unstated ($q = \mathsf{U}$), $\Gamma$ asserts only $\text{cd} \Rightarrow (q = \text{cz})$ and reading $q$ propagates definedness `var_defs[q] = cd` (so bypassed branches stay unaffected while unguarded evaluation at `d = 0` yields `undefined` $\mapsto$ `unsettled`).
   - *Hybrid Boolean leaf $h$:* The three labels (`yes`, `no`, `unsettled`) denote **two truth assertions plus absence of assertion**, not two truth pins plus their union. `yes` asserts $[\text{cd}_h, \text{sem}_h]$, `no` asserts $[\text{cd}_h, \neg \text{sem}_h]$, and `unsettled` asserts neither ($[]$), while $\text{cd}_h \Rightarrow (\text{sem}_h \leftrightarrow \text{cz}_h)$ sits in $\Gamma$ and reading $h$ in any gate or formula node propagates $\text{cd}_h$. At `d = 0` under an exempt branch `exempt or h`, both `yes` and `no` yield `inconsistent` whereas `unsettled` yields `yes` — proving that classical 2-pin completion ($\mathsf{U} = \top \cup \bot$) is invalid on partial hybrid leaves and that liveness and outcome tables must evaluate all 3 labels directly on every partial leaf $h \in P$.
4. **Congruent window/set membership (`in_range`):** An imported interval or set declaration represents a constant period or list tested via `in_range(x, W)`. When `W` is unknown, `in_range(x, W)` is represented by one shared uninterpreted first-order predicate $\mathsf{P}_W(x)$ per parameter, preserving congruence ($x_1 = x_2 \Rightarrow \mathsf{P}_W(x_1) \leftrightarrow \mathsf{P}_W(x_2)$) and excluded middle ($\mathsf{P}_W(x) \lor \neg \mathsf{P}_W(x)$).

### 1.4 Theorem 1 (Galois Monotonicity / No-Reversal Law)
*Statement.* Under fixed $R_D$, adding compatible factual constraints $H$ gives $\Gamma' = \Gamma \land H \subseteq \Gamma$ and:
$$\mathcal{A}(D, \Gamma', q) \;\subseteq\; \mathcal{A}(D, \Gamma, q).$$
Keeping $\mathcal{A}_\Gamma = \emptyset$ when $\Gamma$ is unsatisfiable preserves this inclusion everywhere. A genuinely settled proof ($\mathcal{A} = \{v\}$) can never reverse from $\top$ to $\bot$ under compatible evidence. Any unsound tightening ($\Gamma_{\text{approx}} \subsetneq \Gamma$, such as inferring $v \ge 0$ from `"USD"`, or defaulting silent record overrides) violates Galois soundness $\Gamma \subseteq \gamma(\alpha(\Gamma))$. $\square$

### 1.5 Theorem 2 (Exact Relational Scope Reuse & Interchangeability Converse)
Let scope $S$ have private internals $I$, boundary $B$ (inputs, outputs, shared quantities), and relation $R_S(I, B)$. Define its **existential relational interface** $\Phi_S(B) = \exists I\, R_S(I, B)$.

*Statement.*
1. *(Sufficiency — Exact Reuse):* For every surrounding computation $E(B, Z)$ with $I \notin \operatorname{FV}(E)$,
   $$\exists I\,\bigl[R_S(I, B) \land E(B, Z)\bigr] \;\equiv\; \Phi_S(B) \land E(B, Z).$$
2. *(Necessity — Exact Interchangeability):* Two scopes $S_0, S_1$ are interchangeable in every boundary-respecting relational context (able to test tuple feasibility) iff $\Phi_{S_0}(B) = \Phi_{S_1}(B)$.

*Proof.* (1) Existential quantification distributes over conjunction when $I$ is not free in $E$. (2) If $\Phi_{S_0}(B) \neq \Phi_{S_1}(B)$, pick $b^* \in \Phi_{S_0} \triangle \Phi_{S_1}$; the context testing $b = b^*$ distinguishes them. $\square$

*Counterexample against standalone output sets:* $S_0(x) = x$ and $S_1(x) = 1 - x$ on $\{0, 1\}$ share identical output image $\{0, 1\}$, yet $S(x) = x$ flips from universally true to universally false.

---

## 2. Exact Relational Revision and Multi-Scope Change Propagation

### 2.1 Theorem 3 (Exact Revision on General Answer Relations)
Let $x$ denote external factual inputs, $b$ the shared scope boundary, $y$ an answer of arbitrary type (Boolean, numeric, date, set), $\Phi_t(b)$ the scope's boundary relation at version $t$, and $E(x, b, y)$ the surrounding computation. Define the **answer relation**:
$$\Psi_t(x, y) \;=\; \exists b\,\bigl[E(x, b, y) \land \Phi_t(b)\bigr].$$

*Statement A (Exact Preservation Criterion).* Define the changed-input region $\Delta(x) = \exists y\,[\Psi_0(x, y) \oplus \Psi_1(x, y)]$. Then:
$$\Gamma \land \Delta \text{ is UNSAT} \quad\Longleftrightarrow\quad \forall x \in \Gamma,\;\; \{y : \Psi_0(x, y)\} = \{y : \Psi_1(x, y)\}.$$

*Statement B (Incremental Additions & Removals with Alternate Witnesses).* Let $A = \Phi_1 \setminus \Phi_0$, $D = \Phi_0 \setminus \Phi_1$, and $\operatorname{Img}_E(P) = \{(x, y) : \exists b\, E(x, b, y) \land P(b)\}$. Then:
$$\Psi_1 \setminus \Psi_0 \;=\; \operatorname{Img}_E(A) \setminus \Psi_0, \qquad\qquad \Psi_0 \setminus \Psi_1 \;=\; \operatorname{Img}_E(D) \setminus \Psi_1.$$
*Proof.* A newly supported $(x, y) \in \Psi_1 \setminus \Psi_0$ must have a witness $b \in \Phi_1$; if $b \in \Phi_0$, then $(x, y) \in \Psi_0$, contradiction, so $b \in A$. Symmetrically for removals, preserving answers that retain an alternate witness in $\Phi_1$. $\square$

*Statement C (Exact $O(m)$ Simultaneous Multi-Scope Telescoping with Cancellation).* When $m$ scopes change simultaneously from $S^{(0)}$ to $S^{(1)}$, form hybrid answer relations $\Psi^{(0)}, \Psi^{(1)}, \dots, \Psi^{(m)}$ updating one scope at a time. Pointwise in $(x, y)$:
$$\mathbf{1}[\Psi^{(0)}(x, y)] \oplus \mathbf{1}[\Psi^{(m)}(x, y)] \;=\; \bigoplus_{j=1}^m \Bigl(\mathbf{1}[\Psi^{(j-1)}(x, y)] \oplus \mathbf{1}[\Psi^{(j)}(x, y)]\Bigr).$$
Quantifying $\exists y$ *after* the pointwise XOR yields the exact changed-input region across arbitrary output types, preserving exact cancellations ($a \to b \to a$) and capturing simultaneous activations where naïve first-order Boolean derivatives fail (**1,024 / 8,192** failures across all 256 Boolean functions $F(s_1, s_2, r)$; **0 / 8,192** for exact telescoping and $m=2$ Boolean Taylor with $D^2_{s_1 s_2} F$). $\square$

### 2.2 Symbolic Amendment Change Region $\Delta(P_1, P_2)$ & Shared-vs-Defined Partition
When an amendment updates $P_1$ to $P_2$, keep primitive shared record-observation variables $x_{\text{obs}}$ identical across both versions while alpha-renaming **every** `source` declaration and **every** quantity defined by an `equals` expression or definitional constraint (including hybrid `equals` + `record` quantities such as derived utilization or timeliness, unless explicitly pinned in `shared_obs_ids`) per version ($p_1, d_1$ vs. $p_2, d_2$). Sharing a hybrid defined quantity across versions would conjoin $q = \text{rhs}_1$ and $q = \text{rhs}_2$ onto one variable and spuriously collapse the change band to UNSAT.

The **mutually-admissible divergence region** is:
$$\Delta_{\text{val}}(P_1, P_2) \;=\; \bigl\{\, (x_{\text{obs}}, z) \;\big|\; \exists p_1, d_1, p_2, d_2:\; \Gamma_{\text{obs}} \land R_1 \land R_2 \land \mathrm{def}_1 \land \mathrm{def}_2 \land (P_1 \neq P_2) \,\bigr\}.$$
This synthesizes concrete witnesses on records both versions admit and define (e.g., exposures in `[$2.5M, $5.0M)` under `$10M -> $20M` Borrowing Base, or `15..30` days under `14 -> 30` return window); full cross-domain preservation (including admissibility changes $\Gamma_1 \triangle \Gamma_2$) is governed by Theorem 3A's $\Delta(x)$.

---

## 3. Unified Credal-Relational Composition, 5-State McCarthy Congruence, and Exact Probability Solvers

When a program couples a symbolic observation region $\Gamma$ with $k$ discrete semantic leaves $Z_1, \dots, Z_k$ (both clause-scoped and record-scoped) having marginal distributions $\mathbf{m}_i \in \Delta(\mathcal{V})$, define the Fréchet–Hoeffding credal set:
$$\mathcal{M}(\mathbf{m}_1, \dots, \mathbf{m}_k) \;=\; \bigl\{\, \pi \in \Delta(\mathcal{V}^k) \;\big|\; \operatorname{marg}_i(\pi) = \mathbf{m}_i\;\; \forall i \,\bigr\}.$$

### 3.1 Theorem 4A (Exact 5-State Myhill–Nerode Congruence for McCarthy Sequential Partiality)
Inside a concrete world $x \in \Gamma$, every subexpression evaluates in $\mathbb{B}_\perp = \{T, F, \perp_{\text{undef}}\}$ under Z3's exact left-to-right short-circuiting semantics — **McCarthy's sequential partial logic**:
- $\neg_M(T) = F,\; \neg_M(F) = T,\; \neg_M(\perp) = \perp$;
- $F \land_M y = F,\; \perp \land_M y = \perp,\; T \land_M y = y$;
- $T \lor_M y = T,\; \perp \lor_M y = \perp,\; F \lor_M y = y$;
- $\operatorname{if}_M(T, t, e) = t,\; \operatorname{if}_M(F, t, e) = e,\; \operatorname{if}_M(\perp, t, e) = \perp$.

Lift each operator pointwise to all $2^3 = 8$ subsets $S \subseteq \mathbb{B}_\perp$, where $\emptyset$ denotes factual inconsistency (strictly absorbing across disjoint completion products). At the program root, observable evaluation maps $\{T\} \mapsto \text{yes}$, $\{F\} \mapsto \text{no}$, $\emptyset \mapsto \text{inconsistent}$, and every other subset (multi-valued $\{T, F\}$ or containing $\perp_{\text{undef}}$) to `unsettled`.

*Why 4 states fail:* On `g_1 = (s and x > 0)` vs. `g_2 = (s and 1/x > 0)` over $x \in \{-1, 0, 1\}$, `s = yes` produces $\{T, F\}$ for `g_1` and $\{T, F, \perp\}$ for `g_2`. Collapsing both to `unsettled` loses the distinction required by the parent `if(g, yes, yes)`, which evaluates to `yes` on `g_1` and `unsettled` (`undefined`) on `g_2`.

*Statement (Exact 5-State Quotient Theorem).* The coarsest syntactic congruence (Myhill–Nerode quotient) on $2^{\mathbb{B}_\perp}$ with respect to $(\neg_M, \land_M, \lor_M, \operatorname{if}_M)$ and root observability has **exactly five equivalence classes**:
$$\mathcal{V}_5 \;=\; \bigl\{\, \top = \{T\},\;\; \bot = \{F\},\;\; \mathsf{U} = \{T, F\},\;\; \mathsf{D} = \{\{\perp\}, \{T, \perp\}, \{F, \perp\}, \{T, F, \perp\}\},\;\; \mathsf{K} = \emptyset \,\bigr\}.$$
Specifically:
1. **Exact congruence:** All four operators are well-defined on $\mathcal{V}_5$ across all $8 + 64 + 64 + 512 = 648$ subset tuples (`0/648` violations), preserving $\operatorname{if}_5(\mathsf{U}, \top, \top) = \top$ while keeping $\operatorname{if}_5(\mathsf{D}, \top, \top) = \mathsf{D}$.
2. **Exact associativity & n-ary parity:** $\land_5$ and $\lor_5$ are strictly associative across all $5^3 = 125$ triples and match Z3's n-ary left-to-right short-circuiting `_build_formula_z3` identically (`0/125` mismatches).
3. **Commutativity boundary:** $\land_5$ and $\lor_5$ are commutative on $\{\top, \bot, \mathsf{U}, \mathsf{K}\}$ and non-commutative strictly on $\mathsf{D}$ ($\bot \land_5 \mathsf{D} = \bot \neq \mathsf{D} = \mathsf{D} \land_5 \bot$; $\top \lor_5 \mathsf{D} = \top \neq \mathsf{D} = \mathsf{D} \lor_5 \top$).
4. **Absorbing inconsistency & bitmask closure:** $\mathsf{K}$ is strictly absorbing in every operator; merging completion sets across non-partial leaf axes preserves $\mathcal{V}_5$ exactly via bitmask (`yes=1, no=2, unsettled=4, undefined=8, inconsistent=16`; `0/25` mismatches), projecting $\mathsf{D} \mapsto \mathsf{U}$ strictly at the root. $\square$

### 3.2 Theorem 4B (Credal-Relational Projection, Bag-Collapsed Vorob'ev Tree-LP, and World-Conditioned LP)
Let $\mathcal{K}_S$ be a scope's feasible joint distributions over $(I, B)$ and $\mathcal{K}_E$ external distributions over $(B, Z)$.

*Statement 1 (Exact Scope Projection & Conditioning).* The achievable external distributions of $S \circ E$ are $\{\nu \in \mathcal{K}_E : \nu_B \in \operatorname{proj}_B \mathcal{K}_S\}$ (by Markov gluing $p(i, b, z) = \mu(i, b)\nu(b, z)/\mu_B(b)$), and for boundary-visible evidence $H(B)$, $\operatorname{proj}_B(\mathcal{K}_S \mid H) = (\operatorname{proj}_B \mathcal{K}_S) \mid H$.

*Statement 2 (Exact Bag-Collapsed Vorob'ev Tree-LP over $\mathcal{V}_5$).* Partition coupled atoms (open gates, repeated leaves, domain constraints, and indirect raw-variable coupling chains across gates and constraints, ignoring exact constants) into disjoint enclosing bags $B$ (taking contiguous argument spans inside n-ary `and`/`or` whenever any child is non-total, preserving $\land_5$/$\lor_5$ left-to-right order). Compute each bag's exact $\mathcal{V}_5$ table once via Z3 supervaluation (3 labels for partial hybrid leaves, 2-pin bitmask merge for total leaves). Arranging bags and residual read-once leaves into a junction tree $\mathcal{T}$ with local distributions $\pi_v$ over reachable child state tuples in $\mathcal{V}_5$ enforcing separator marginal agreement (omitting the final reachable state via $\sum \pi_v = 1$) and projecting $\mathsf{D} \mapsto \mathsf{U}$ at the root attains the **exact** global Fréchet–Hoeffding extrema in:
$$N_{\text{LP}} \;=\; \sum_{v \in \mathcal{T}} \bigl|\text{admissible}(v)\bigr| \;\le\; |\mathcal{T}|\, d^{w+1}$$
sparse LP variables (`bounds=(0, None)`). Verified: **0/60 errors** on $\mathcal{FOUR}$ (1D-box fails **45/60**, max error `0.2803`), **0/1,601 errors** across random coupled programs, **0/15 errors** on mixed `inconsistent` + `undefined` partial-gate programs, exact solution of 10-leaf `if(s and 1/x > 0, yes, yes) and c0..c8` in 107 variables, and exact 64-leaf ternary solution ($3^{64} = 3.43 \times 10^{30}$ states) in 567 variables.

*Statement 3 (Exact Homogenized World-Conditioned Vorob'ev LP — Cross-Branch Shared Boundaries).* When a small shared boundary $S$ (repeated leaves across distant branches, gate leaves, constrained/partial leaves) and open gates $G_{\text{open}}$ would force LCA subtree collapsing into an oversized bag while every residual leaf in $R = \text{leaves} \setminus S$ occurs at most once in the folded formula:
1. Project $\Gamma$ onto the realizable worlds $W = \{(b_S, v_G)\}$, where each total leaf/gate takes $\{\top, \bot\}$ and each partial leaf/gate takes $\{\top, \bot, \mathsf{D}\}$.
2. Stratify any joint distribution over $(S, R)$ by $\alpha_u = P(S = u) \ge 0$ ($\sum_u \alpha_u = 1$, matching read $S$-marginals, skipping strata with exact zero marginal mass). Let $W(u) \subseteq W$ be the worlds compatible with stratum $u$ (`yes` compatible with $\top$, `no` with $\bot$, `unsettled` with all modes including $\mathsf{D}$). If $W(u) = \emptyset$, route $\alpha_u$ to `inconsistent`.
3. Otherwise, build one homogenized bottom-up Vorob'ev tree over $R$ summing to $\alpha_u$, where each residual leaf $i \in R$ allocates one shared triple summing to $\alpha_u$ replicated across all $|W(u)|$ coordinates, and internal nodes propagate reachable tuples in $\{\top, \bot, \mathsf{U}, \mathsf{D}\}^{|W(u)|}$ via $(\neg_5, \land_5, \lor_5, \operatorname{if}_5)$. A root tuple maps to `yes` iff all entries are $\top$, `no` iff all entries are $\bot$, else `unsettled`.
4. Constrain global residual marginals $\sum_u \pi_{i, v}^{(u)} = m_i(v)$ for all read $i \in R$ and solve with `bounds=(0, None)`.

*Proof.* Conditioning on $S = u$ factors the joint distribution into mixture weights $\alpha_u$ and conditional distributions over $R$ whose unconditional marginals sum to $m_i$. Within fixed $u$, each world $w \in W(u)$ specializes the formula to a read-once tree over $R$, so the product automaton over $W(u)$ tracks exact joint world outcomes across every shared reading of $R$, and Vorob'ev gluing constructs a valid joint distribution on $R$ for every feasible homogenized tree table. $\square$

*Numerical Verification.* Exact 6-decimal match against $3^9$ dense LP on cross-branch `(X and c0..c3) or (not X and d0..d3)`, repeated-leaf, constrained `timely`, `paid != waived` + 7 leaves, and 20/20 random trials on cross-branch partial-gate `((X and 1/x > 0) or (not X and c0..c2))` (`gap = 0.0`, zero MILPs); solves 25-leaf cross-branch ($3^{25} = 8.47 \times 10^{11}$ states) in 714 LP variables.

### 3.3 Theorem 5 (Exact Supervaluation Pricing, Unified Enclosure Contract, & Unbounded Simplex Duals)
For general high-treewidth components outside tree and world-conditioned regimes, minimize $z^\star = \min_{\lambda \ge 0} \sum_s \lambda_s c(f(s))$ subject to $A\lambda = b$ (including $\sum_s \lambda_s = 1$) using **unbounded upper limits (`bounds=(0, None)`)**, initialized by the ULP-exact $O(k \log k)$ comonotonic coupling ($\le 2k+1$ columns, preserving every positive step interval $b > a$ without float-midpoint rounding or width cutoffs) and exact zero-mass pruning ($m_i(v) == 0.0$ strictly, never dropping positive $10^{-13}$ mass).

*Simplex Dual Exactness:* Because $\sum_s \lambda_s = 1$ and $\lambda \ge 0$ already enforce $\lambda_s \le 1$, imposing an explicit box $\lambda \le 1$ creates spurious upper-bound duals $z_U$ at degenerate vertices where $U = b^\top y + \mathbf{1}^\top z_U \neq b^\top y$ (causing equality-dual reduced cost $c_s - a_s^\top y < 0$ on already-optimal columns). Using `bounds=(0, None)` guarantees $U \equiv b^\top y$ and $c_s - a_s^\top y \ge 0$ for every column in the master pool.

1. **Exact Factored Supervaluation Pricing:** When the realizable worlds $W$ contain no unbypassed $\mathsf{D}$ inside the folded formula, encode active-world indicators and per-world read-once lifting directly in the MILP, yielding exact 4-outcome indicators (`exact_enclosure = True`, zero approximation gap, no-good cuts unneeded except as a numerical safeguard).
2. **Unified Outer-Enclosure Pricing & Master Retention Law:** For arbitrary unfactored components, given any sound outer enclosure $f(s) \in \widehat{\mathcal{O}}(s)$, price via $\ell_c(s) = \min_{o \in \widehat{\mathcal{O}}(s)} c(o) \le c(f(s))$ (automatically giving `min P(U) -> 0` rather than $\mathbf{1}[K_3 = \mathsf{U}]$, folding implied constrained leaves, and separating guaranteed vs. possible inconsistency). **Always retain every Z3-evaluated column $(a_{s^*}, c(f(s^*)))$ in the master LP even when non-improving at the current dual**, while cutting $s^*$ from future MILP searches over unseen states. With restricted optimum $U$ and valid pricing bound $L \le \min_{s \text{ unseen}} [\ell_c(s) - a_s^\top y]$,
   $$U + \min(0, L) \;\le\; z^\star \;\le\; U.$$

### 3.4 Cutoff-Free Structural Inconsistency Reachability Across All Backends
All four probability backends (`dense`, `tree`, `tree_conditioned`, `colgen`) obey one observable contract: `"inconsistent"` appears in `frechet` **iff** inconsistency is structurally reachable under $\Gamma$, i.e. $\exists s \in \mathcal{V}^k$ with $F_\Gamma(s) = \mathsf{K}_{\text{fact}}$ (recording `[0.0, 0.0]` when structurally possible with zero assigned mass under current marginals, and omitted when no reading can make $\Gamma$ unsatisfiable).

*Theorem (Exact First-Order Component Factorization & Quantified Decision Procedure).* Assume $\Gamma$ is satisfiable.
1. **Pin monotonicity:** Since leaving any leaf `unsettled` strictly removes its literals ($\mathrm{lits}(s) \subseteq \mathrm{lits}(b)$ for every Boolean completion $b$ of $s$, including partial hybrid leaves), $\exists s \in \mathcal{V}^k$ with $\Gamma \land \mathrm{lits}(s)$ UNSAT iff $\exists b \in \{\top, \bot\}^{|C|}$ on the constrained leaves $C$ with $\Gamma \land \mathrm{lits}(b)$ UNSAT.
2. **Complete first-order symbol factorization:** Walk every `is_app` node in `enc.gamma + enc.aux` and `sem_defs` to collect **all** uninterpreted declarations of arity $\ge 0$ (both 0-ary variables and $\ge 1$-ary predicates like `__in_range__W`, excluding exact-bound constants from creating edges). Partition $C$ into connected components $C_1, \dots, C_r$. Distinct components share no non-constant unknowns, so inconsistency is reachable iff it is reachable in some component $C_a$. Singleton components are settled in zero extra checks by single-leaf `implied_by_inputs()`.
3. **Quantified projection & deadline-bounded exact fallback:** For each multi-leaf component $C_a$ ($|C_a| \ge 2$) with constraints $\Gamma_a$ and partial leaf definedness formulas $D_a$:
   - If $\Gamma_a \cup D_a$ contains only quantifier-free `Bool`/`Int`/`Real` (no `String` sort and no $\ge 1$-ary uninterpreted function), existence of an unsatisfiable pin is decided in one solver query:
     $$\exists b \in \{0, 1\}^{|C_a|},\; \forall X_a,\; \neg\!\left(\Gamma_a(X_a, b) \land \bigwedge_{cd \in D_a} cd(X_a, b)\right),$$
     where $X_a$ collects every 0-ary uninterpreted constant in $\Gamma_a \cup D_a$ outside $C_a$.
   - Otherwise (or if Z3 returns `unknown`), enumerate $b \in \{\top, \bot\}^{|C_a|}$ under a **total** wall-clock budget `timeout_ms`, returning `True` on the first `unsat` and raising `SolverTimeout` if the total budget expires. Zero arbitrary size cutoffs ever alter the mathematical contract. $\square$

### 3.5 Theorem 6 (Exact Fréchet-Decisive Early Stopping Over Unread Leaves & $\Gamma$-Dead Invariance)
At intermediate execution state $\psi$, let $E \subseteq \{1, \dots, k\}$ be evaluated leaves and $U = \{1, \dots, k\} \setminus E$ unread leaves.
1. **$\Gamma$-Dead Invariance:** Any leaf $\ell_i$ whose 3-valued tensor slice satisfies $F_\Gamma(s_{-i}, \top) = F_\Gamma(s_{-i}, \bot) = F_\Gamma(s_{-i}, \mathsf{U})$ for all $s_{-i}$ (preserving partial leaves whose `yes`/`no` pins are inconsistent while `unsettled` is admissible) has identically zero effect on every bound and witness; skipping it is lossless.
2. **Unread-Unconstrained Fréchet Early Stopping:** Enforcing marginal rows **only** for $i \in E$ (leaving every unread $j \in U$ unconstrained across $\Delta(\mathcal{V})$) stops execution losslessly the instant `decisive` is unique — zero arbitrary probability cutoff.

---

## 4. Exact Global Minimax Batch Scheduling and Active Inquiry

Separate predictive continuation probabilities $q_i = P(X_i \text{ does not stop execution})$ available *before* a read from credal distributions returned *by* a read.

### 4.1 Theorem 7 (Unified Split-and-Order Exact $O(k + G^2)$ Minimax Batch Scheduling)
Let $k$ leaves sit across $G$ disjoint shared-prefix contexts, where context $g$ has $k_g$ leaves, setup cost $h_g$, per-leaf cost $u_g$, batch cost $C_g(B) = h_g + |B| u_g$, $Q_g = \min_{i \in g} q_i$, $C_g = h_g + k_g u_g$, and $q_* = \min_g Q_g$. Across the entire Fréchet polytope $\mathcal{M}$, the sharp worst-case expected cost of ordered batches $B_1, \dots, B_m$ — simultaneously attained by one common-uniform coupling $U \sim \mathrm{Uniform}[0, 1]$ — is:
$$J(B_1, \dots, B_m) \;=\; C(B_1) \;+\; \sum_{t=2}^m C(B_t) \min_{i \in B_1 \cup \dots \cup B_{t-1}} q_i.$$

*Normal-Form Theorem & $O(k + G^2)$ Recurrence.* Over all $k! \cdot 2^{k-1}$ mixed split-and-order partitions, an optimal schedule is a strictly decreasing record-setter chain $Q_{a_1} > \dots > Q_{a_r} = q_*$ (each context read whole or probed via one minimum-$q$ leaf) followed by all deferred leaves merged per context at multiplier $q_*$, with local excess over baseline $q_* \sum_g C_g$:
$$W_g(p) \;=\; \min\!\Bigl\{\, (p - q_*) C_g,\;\; p(h_g + u_g) - q_* u_g \,\Bigr\} \quad (\text{probe when } k_g > 1),$$
$$F(g) = \begin{cases} 0, & Q_g = q_*, \\ \min_{j : Q_j < Q_g} [W_j(Q_g) + F(j)], & Q_g > q_*, \end{cases} \qquad J_* = q_* \sum_g C_g + \min_g [W_g(1) + F(g)].$$

*Whole-Context Coupling Corollary:* When a shared-prefix context contains both short-circuiting leaves ($q = q_{\text{forecast}}$) and non-short-circuiting siblings ($q = 1.0$), passing the **entire** context into `plan_conjunction_schedule` lets the optimizer choose whole vs. probe directly from $h_g, u_g, q$, never paying a shared prefix twice by pre-splitting siblings out of the context.

*Additional Corollaries:* (1) Single-context full batching beats probing iff $q_* \ge \frac{(k-1)u}{h + (k-1)u}$ (`0.074` on $k=5, h=3000, u=60$); (2) two-context whole-batch order puts $1$ before $2$ iff $C_1(1 - Q_2) \le C_2(1 - Q_1)$; (3) interval forecasts $q_i \in [\ell_i, u_i]$ reduce exactly to upper endpoints $u_i$; (4) randomization cannot beat $J_*$. Verified across 850 exhaustive brute-force instances (**0 violations**).

### 4.2 Adaptive-Submodular Follow-Up Inquiry ($EC^2$ / DRD)
Under a prior over finite worlds $h \in \mathcal{H}$ partitioned into decision classes $H_o$, myopic 1-step VOI can vanish identically on live variables ($\mathrm{VOI}(A) = 0$ on $A \land B$ at $p_A = 0.8, p_B = 0.5$). Equivalence Class Edge Cutting ($EC^2$), selecting $\arg\max_q \Delta_{EC^2}(q \mid \psi) / c_q$, is strictly positive on every live variable and adaptive-submodular with an $O(\log(1/p_{\min}))$-competitive guarantee.

---

## 5. Behavioral Congruence, Parametric Discipline, and Prompt-Cached Economics

### 5.1 Theorem 8 (Myhill–Nerode Behavioral Congruence & Dependency Completeness)
Define $x \approx_{\mathcal{Q}, \mathcal{U}} x'$ iff every supported question $q \in \mathcal{Q}$ agrees after every allowed update sequence $u_1, \dots, u_t \in \mathcal{U}^*$. Adding questions refines the retained partition ($\sim_{\mathcal{Q} \cup \{q_{\text{new}}\}} = \sim_{\mathcal{Q}} \cap \ker(q_{\text{new}})$); update congruence requires retaining currently short-circuited distinctions whenever allowed updates can expose them, while specializing *execution* lazily to current demand.

For source selection, the exact contract is $\Psi_{\text{selected}}(x, y) \equiv \Psi_{\text{full corpus}}(x, y)$, achieved by least-fixed-point closure $C_{n+1} = C_n \cup \bigcup_{s \in C_n} \operatorname{Dep}(s)$ over complete directed `mention -> definer_cids` posting lists without document-frequency deletion.

### 5.2 Performance Dispatch vs. Semantic Cutoffs (Parametric Discipline)
Every constant in the solver (`DENSE_LP_MAX_LEAVES`, `BAG_MAX_LEAVES`, `|S| <= 3, |W| <= 4`) is strictly a **performance dispatch boundary** selecting among mathematically identical exact algorithms — never a semantic shortcut that alters the answer. Whenever an exact operation hits a compute or spend limit, it raises an explicit processing stop (`EvidenceLimit`, `SolverTimeout`), never masquerading as `unsettled` or `preserved_zero_work`.

### 5.3 Concolic Prefill Duality & Exact Prompt-Cached Economic Law
- **Concolic Boundary Projection:** Z3 projects a compiled scope $P$ onto concrete boundary witnesses $\mathcal{W}(P)$ verified in one 0.2s zero-decode batch of 0-hop prefill checks ($0.99$ accuracy regime), avoiding multi-hop AST self-review failure.
- **Prompt-Cached Break-Even Law:** Against a whole-corpus reasoning reader with provider prefix-cache factor $\gamma \in (0, 1]$, amortized compilation over $N$ executions breaks even iff
  $$C_{\text{build}} + C_{\text{maint}} + N\, C_{\text{exec}} \;<\; C_{\text{direct}} + (N - 1)\,\gamma\, C_{\text{direct}},$$
  requiring **both** bounded build cost ($C_{\text{build}}$ small enough to amortize in a few queries) **and** $C_{\text{exec}} \ll \gamma C_{\text{direct}}$. At Baseten's published cache-input rates (`DeepSeek-V4-Flash` `$0.028/M` cache-in $\Rightarrow$ `$0.00309` warm at 100k, `$0.01132` at 389k, `$0.02874` at 1M; `DeepSeek-V4.1-Flash` `$0.007/M` cache-in [43× discount] $\Rightarrow$ `$0.00193` at 100k, `$0.00437` at 389k, `$0.00954` at 1M; `/v1/systemone` zero cross-request cache discount), beating a 43×-cached 1M-context reader by an order of magnitude on prose-heavy corpora requires keeping compilation bounded (`~$0.007–$0.015`) and moving hot-path execution onto trained low-cost prefill operators (`groundhog-1` at `$0.035/M` + prefill span/value binding + assertion-ledger invalidation $\Rightarrow$ `~$0.00039` per prose-heavy update, 11–24× cheaper than cached `V4.1-Flash` and 29–73× cheaper than cached `V4-Flash`).

---

# Section II — Direct Applications to the Intended System and Roadmap

## 1. Exact Mapping From Mathematical Results to System Design

| Mathematical Result | Direct Architectural Mechanism | Failure Mode Eliminated |
|---|---|---|
| **Single Quantity Identity & Partial-Assertion Semantics** (§1.3, Thm 1) | Unified compiler language `{"quantities", "constraints", "answer"}` lowered by `written.py` with link-time Z3 dry-encoding (`dry_encode_program`) and multi-diagnostic `ProgramLinkError`; pure `equals` substituted along evaluation paths; hybrid `equals` + `record` splits asserted values (`cd ∧ q = cz`) from absence of assertion (`cd ⇒ q = cz`, `var_defs[q] = cd`); corpus-level standing `source` values (never negation-as-failure overrides on extractor silence); congruent `in_range(x, W)` via shared predicate $\mathsf{P}_W$ | Fixes global `ratio == n/d` erasing bypassed `d = 0` records, preserves `2 + 3 != 4` contradictions, prevents `record ▷ source` from reversing Theorem 1 or corrupting undisclosed adjustments, prevents `in_range(d, W) and not in_range(d, W)` SAT, and catches sort/translation defects during 1-shot link repair |
| **Credal-Relational Scope & General Revision** (Thms 2, 3, §2.2) | First-class named callable `RuleScope`s ($\Phi_S(B) = \exists I\, R_S$); navigation-only `semantic_map` (zero typed values); `find_program_disagreement` alpha-renaming all `source` and all `equals`-defined quantities (including hybrid `equals` + `record`); $O(m)$ pointwise XOR telescoping before $\exists y$ | Removes index-hallucinated scalars (`Alternate Base Rate = 0.50%`), fixes false `"equivalent"` on hybrid `bbup`/`timely` diffs, and handles simultaneous multi-scope amendments (`0/8,192` errors) |
| **5-State McCarthy Congruence ($\mathcal{V}_5$) & World-Conditioned LP** (Thms 4A, 4B) | `_total` checks both gates and `partial_leaves`; `_plan_tree` preserves contiguous argument spans under partial `and`/`or`; `_frechet_tree` and `world_lp.py` propagate exact reachable $\mathcal{V}_5$ states bottom-up (collapsing $\mathsf{D} \mapsto \mathsf{U}$ at root); Regime 2B (`tree_conditioned`) solves cross-branch shared boundaries and cross-branch partial gates in one sparse LP (`bounds=(0, None)`) | Eliminates tree/world-LP refusal on division-by-zero gates (`if(s and 1/x > 0, yes, yes)` exact in 107 vars), stops `_fold` from erasing partial hybrid leaves, and solves 25-leaf cross-branch formulas in 714 LP vars with `gap = 0.0` |
| **Exact Supervaluation Pricing, Unbounded Duals, & Cutoff-Free Inconsistency Reachability** (Thm 5, §3.4) | `bounds=(0, None)` across all LPs; strict `m_i(v) == 0.0` pruning + ULP-exact `_comonotonic_columns`; `_ExactSupervalPricer` + outer enclosure $\ell_c(s) = \min_{o \in \widehat{\mathcal{O}}(s)} c(o)$ with master column retention; `_Analysis.inconsistent_reachable()` via complete first-order `_z3_symbols` (arity $\ge 0$) hypergraph components + `ForAll` projection + total-deadline enumeration | Fixes HiGHS `-1` reduced-cost dual anomaly on optimal columns, fixes `min P(U)` pricing bug, preserves sub-$10^{-15}$ support, and aligns `"inconsistent"` keys across all four backends without any hardcoded leaf-count cutoff |
| **Whole-Context Minimax Scheduling & Unread Early Stopping** (Thms 6, 7) | Active-slot filtering seeded from gates + constraints + all hybrid `equals` equations (skipping only truly unused plain observations); whole-context grouping ($q = 1.0$ for non-settling siblings) into $O(k + G^2)$ `plan_conjunction_schedule` in USD; unread-unconstrained `evaluate_unread_frechet` stopping; `workspace.observations` + `workspace.judgments` caches | Stops double-prefix billing on mixed contexts, preserves contradiction checks on hybrid slots, eliminates arbitrary early-stop cutoffs, and makes cross-question/amendment reuse `$0` on identical facts |
| **Myhill–Nerode Congruence, Open-World Pull–Push, & Parametric Discipline** (Thm 8, §5.2–5.3) | Complete directed `mention -> definer_cids` posting lists; chunk-level `modifying_cids()` + unfiltered verbatim `amendment_impact_scan`; position-independent `(doc_id, doc_version, local_idx)` occurrences; atomic `stage_update -> publish` relocating both `program` and `written_program`; explicit `EvidenceLimit`/`SolverTimeout` + full `parse_errors.jsonl`/`reasoning_tokens` telemetry; bounded compilation (`deepseek_v41_1017` `low`) + Stage 3 concolic prefill check + Stage 4 trained `groundhog-1`/prefill span binding | Eliminates arbitrary frequency/length/count cutoffs, prevents `$0.08–$0.16` unthrottled compile blowups, surfaces truncation vs. syntax failures transparently, and drives prose-heavy updates to 11–24× below 43×-cached 1M-context reasoning |

---

## 2. Sequenced Four-Stage Roadmap

1. **Stage 1 — Clean Subtractive Foundation, Complete 5-State Exact Solver, & Telemetry-Verified Hot Path *(Active on `stage1-foundation`: `WORKER_SPEC_01D_REVISED` + Amendments 1–3)*:**
   - Complete the offline contract suite (5-state McCarthy congruence across `tree` and `tree_conditioned`, hybrid `equals` + `record` cross-version diffing, link-time Z3 dry-encode, consistency-preserving active-slot filtering, cutoff-free `_z3_symbols` `inconsistent_reachable()` including 7-leaf and `in_range` pairs, and `parse_errors.jsonl`/`EvidenceLimit` truncation stops).
   - Run Stage 1A (`USEG` + `USEG_Q4` + `$9M` 3-way `audit_useg_q2.py` at `deepseek_v41_1017` `low`) and Stage 1B (`--family all` into `results/multidoc_bindings_v1/`), auditing mechanistic faithfulness, per-call `reasoning_tokens`, list vs. published-cache-rate spend, `observation_hits`, `judgment_hits`, `skipped_dead_leaves`, `early_stops`, `preserved_zero_work`, and `solver_latency`.
   - Freeze Stage 1 code immediately upon Stage 1B completion (no further tuning on examined `streams_v1`).
2. **Stage 2 — Strictly Blind Multi-Genre Evaluation Against Prompt-Cached Rivals:**
   - Freeze Stage 1 code and pre-register predictions on untouched 389k **`OPCH-agreement`** (vault-keyed via whole-unit read + GPT critic + blind Gemini second reader, prose-heavy so clause-scoped prefill leaves carry primary weight — also testing whether cross-chunk resolved-value conditioning is needed for prose leaves) plus 2–3 fresh unseen multi-document rulebook families (credit, merger + amendment, insurance + endorsements, lease/MSA + amendments) constructed with **silent omissions**, **irrelevant omissions**, **partial/additive bounds**, and genuine `Q1 -> Q2 -> Q3` composition — measured head-to-head against **prompt-cached `DeepSeek-V4-Flash` and `DeepSeek-V4.1-Flash`** at published cache rates.
3. **Stage 3 — Full Credal-Relational Workspace (`RuleScope`s, General Revision, Concolic Prefill Verification, Region Partitions & Assertion Ledger):**
   - Implement first-class callable `RuleScope`s with existential relational interfaces $\Phi_S(B) = \exists I\, R_S$, default-bilattice executable overrides ($\oplus_{\text{ev}}, \oplus_{\text{norm}}, \triangleright$), general answer-relation revision ($\Psi_1 \setminus \Psi_0$, pointwise XOR telescoping before $\exists y$) + zero-call portfolio pruning via $\Delta(P_1, P_2)$, compile-time Z3 $\to$ 0.2s batched 0-hop `bison-1` concolic boundary verification, complete *Question-Is-a-Region* conditional partitions + $EC^2$ inquiry, and a structured factual assertion ledger eliminating whole-paragraph `facts_sha` invalidation and per-update delta scope scans.
4. **Stage 4 — Trainable System One Operators, >1M-Token Scale, Verification Closure & Publication:**
   - Unblock training (authorize Baseten Training Jobs off `403`, Loops, or rented GPU on open weights) to train portable fixed-schema prefill operators (`groundhog-1` at `$0.035/M`, bit-identical, lifting past `bison-1`'s 1–3% proviso ceiling and eliminating `q0vl252` serving jitter) and non-autoregressive span+qualifier heads moving numeric/date binding onto zero-decode prefill — keeping epistemic state strictly in the workspace and semantic skill in the weights.
   - Benchmark 50–100 streaming updates and >1M-token multi-document corpora; complete cold-referee reproductions and a blind owner sample on all headline claims; update `STATE.md`; rewrite `paper/compiled_semantic_programs.tex` around the finished system and unified theory.
