import SemArb.World.Evidence
import SemArb.World.Statement
import SemArb.World.Judgment
import SemArb.World.Query
import SemArb.Realization.Desk
import S1.CanonicalRealization

/-!
# Realization.Latent: the learned canonical realization (`Z*`) at the centre

Specifies the full formal contract of the latent space `Z* = W / ~_{Q,T}` at the centre of SemArb
(North Star §2, Plan §1.5):

1. **Open polymorphic query/answer universe (`QueryUniverse`):**
   - NOT collapsed to scalar leaf labels. `QueryUniverse` carries an open query type `Q` and
     answer family `Ans : Q → Type` spanning graded cash-completion correspondences `C : Ω ⇉ ℚ^n`,
     non-convex credal families `(K, PBox, RandomSet)`, continuation values, capital velocity,
     funded `VoI`, arbitrary-arity scopes, and dual/primal certificates — with `ScalarLeafUniverse`
     (`boolean`, `gradedRational`, `instant`, `symbol`) embedded as one subfamily.
2. **Authenticated permitted-view boundary & transitive factoring:**
   - Every Centre consumer (`assimilate`, `step`, `read`, `predict`, `reason`, `discover`, `train`)
     operates strictly over an `AuthenticatedPermittedView` carrying its `InformationTerm`,
     authenticated `Cut`, and permitted usable records;
   - `permitted_factoring_implies_readout_and_weight_independence` proves both trained weights and
     every readout are identical across tapes differing only in barred records.
3. **Full semantic dynamics, recurrent superposition reasoning, test-time CEGIS, amortized dual
   generation, minute-one semantic initialization, and unified meta-agency (`DeskMove`):**
   - `predict : Theta → Z → Policy → Exog → Horizon → PredDist` models action- and
     exogenous-branch-conditioned successor latent distributions `P_φ(z_t, a_t, u_t, δ)`;
   - `RecurrentReasoner` models multi-step latent reasoning `h_{t,k+1} = R_ψ(h_{t,k}, z_t, q, fb)`
     holding unresolved alternatives in superposition at fixed `z_t`, consuming `exact`'s
     `CheckerVerdict` counterexamples in a closed test-time CEGIS loop, halting provably when
     marginal funded `VoI` falls to latency/liquidity decay (`halt_sound`), and emitting typed
     dual/primal/adversarial/funding-invariant proposals (`ProposalKind`);
   - `discover` handles all three directions (`newListing` minute-one reach, `sourceArrival`
     impact propagation, and `jointUniverse` arbitrary-arity novel-form discovery);
   - `initSubjectFromMeaning` initializes newly listed contracts from `CorpusState × StreamState`
     before the first trade prints;
   - `DeskMove` & `moveValue` place venue acts, source acquisitions (`OpenJob`), reasoning steps,
     exact verification calls, and model training/capacity growth under one bankroll-growth objective.
4. **Two-sided funded bisimulation / value-equivalence quotient (`Eq3_FundedBisimulation`) and
   all five measured realization equations (Eqs. 1–5):**
   - Rules out BOTH constant-encoder collapse (`constant_encoder_fails_consequential_separation`)
     AND vacuous raw-tape copies (`raw_tape_copy_fails_gauge_collapse`);
   - Finite collision-checked `PayloadStore` paired with writer-scoped `SourceVersion` bindings
     (avoiding 256-bit pigeonhole emptiness and keeping distinct bindings with identical bytes
     independent, `distinct_bindings_same_payload_stay_independent`);
   - Checked-enclosure `governingAnswer` (exact governs where established; open branch admits a
     learned answer ONLY inside the exact enclosure, `learned_outside_enclosure_rejected`);
   - Positive MECE 3-way `CheckerVerdict` (`established`, `refuted`, `rejected` with concrete
     acquisition/proof `OpenJob`s).
5. **Proof gate (`latentExactRealization`, `measured_agreement_is_not_global_proof`):**
   - A term of `S1.Realization` is granted ONLY where universal exact equivariance and universal
     exact faithfulness are proved.
-/

set_option autoImplicit false

namespace SemArb
namespace Realization

open SemArb.World

/-! ## 1. Open polymorphic query/answer universe and scalar leaf subfamily -/

/-- Open polymorphic query-and-answer universe of `Z*` (North Star §2).
Keeps the typed family open to cash-completion correspondences, credal laws, continuation values,
funded VoI, arbitrary-arity scopes, and dual proposals alongside scalar leaf judgments. -/
structure QueryUniverse where
  Query : Type
  Answer : Query → Type

/-- Scalar leaf answer tags shared with `rust/dataset` (`dataset::objects::AnswerType`). -/
inductive ScalarAnswerType where
  | boolean
  | gradedRational
  | instant
  | symbol
  deriving DecidableEq, Repr

/-- Concrete carrier for the scalar leaf subfamily. -/
def ScalarAnswerCarrier : ScalarAnswerType → Type
  | .boolean => Bool
  | .gradedRational => ℚ
  | .instant => Instant .utc
  | .symbol => ScopedName

/-- A `Question` paired with a scalar leaf answer tag. -/
structure ScalarLeafQuestion where
  question : Question
  answerType : ScalarAnswerType
  deriving DecidableEq

/-- Embedding of `rust/dataset`'s scalar leaf scorer as one subfamily of `QueryUniverse`. -/
def ScalarLeafUniverse : QueryUniverse where
  Query := ScalarLeafQuestion
  Answer := fun q => ScalarAnswerCarrier q.answerType

/-! ## 2. Authenticated permitted views and permitted steps -/

/-- Information-use regime governing what records may enter a latent state or training batch
(matching `dataset::permission::InformationTerm` and `World.RefrainCondition`). -/
inductive InformationTerm where
  | unrestricted
  | restricted (termId : ScopedName) (barredClasses : List String)
  deriving DecidableEq, Repr

/-- An authenticated usable-cut permitted view (the shared boundary from `rust/dataset`):
binds the active `InformationTerm`, the cryptographic `Cut`, the `prefixCut` table authenticating
`Cut.empty` and `cut`, and the ordered permitted records admitted under `term` before `cut.next`. -/
structure AuthenticatedPermittedView where
  term : InformationTerm
  cut : Cut
  prefixCut : Nat → Option Cut
  authEmpty : prefixCut 0 = some Cut.empty
  authCut : prefixCut cut.next = some cut
  permittedRecords : List Record
  recordsBeforeCut : ∀ r ∈ permittedRecords, r.seq < cut.next

/-- Custody-free content projection of a tape record (stripping physical tape ordinal `seq` so
barred-record padding that shifts physical `seq` stays gauge-equivalent in `PermittedViewEquiv`,
closing `sierra-world-c88f39b.md` §4). -/
def Record.contentProjection (r : Record) : Stamp × What :=
  (r.atStamp, r.what)

/-- Two authenticated permitted views expose the exact same custody-free permitted stream under
the same `InformationTerm`, invariant to barred-record padding and raw tape ordinal shifts. -/
def PermittedViewEquiv (pv₁ pv₂ : AuthenticatedPermittedView) : Prop :=
  pv₁.term = pv₂.term ∧
  pv₁.permittedRecords.map Record.contentProjection =
    pv₂.permittedRecords.map Record.contentProjection

/-- One permitted record stamped with the `InformationTerm` that admitted it and its causal
availability ordinal (`record.seq < availableAt`). -/
structure PermittedRecord where
  term : InformationTerm
  record : Record
  availableAt : Seq
  causal : record.seq < availableAt

/-- One authenticated step advancing an `AuthenticatedPermittedView` with a `PermittedRecord`,
requiring full availability at `nextCut` (`record.availableAt ≤ nextCut.next`, closing
`sierra-world-c88f39b.md` §4 so a record received at `0` with `availableAt = 2` cannot enter at
cut `1`). -/
structure PermittedStep where
  record : PermittedRecord
  nextCut : Cut
  nextPrefixCut : Nat → Option Cut
  nextAuthEmpty : nextPrefixCut 0 = some Cut.empty
  nextAuthCut : nextPrefixCut nextCut.next = some nextCut
  availLeNext : record.availableAt ≤ nextCut.next

/-- Advance an `AuthenticatedPermittedView` by one authenticated `PermittedStep`: advances `cut`
and appends `st.record.record` iff `st.nextCut` is monotonic and `st.record.term = pv.term`. -/
def advancePermittedView (pv : AuthenticatedPermittedView) (st : PermittedStep) :
    AuthenticatedPermittedView where
  term := pv.term
  cut := if pv.cut.next ≤ st.nextCut.next then st.nextCut else pv.cut
  prefixCut := if pv.cut.next ≤ st.nextCut.next then st.nextPrefixCut else pv.prefixCut
  authEmpty := by
    split
    · exact st.nextAuthEmpty
    · exact pv.authEmpty
  authCut := by
    split
    · exact st.nextAuthCut
    · exact pv.authCut
  permittedRecords :=
    if pv.cut.next ≤ st.nextCut.next ∧ st.record.term = pv.term then
      pv.permittedRecords ++ [st.record.record]
    else
      pv.permittedRecords
  recordsBeforeCut := by
    intro r hr
    split at hr
    · rename_i hcond
      have hle : pv.cut.next ≤ st.nextCut.next := hcond.1
      simp only [hle, ↓reduceIte]
      rcases List.mem_append.mp hr with hmem | hmem
      · exact Nat.lt_of_lt_of_le (pv.recordsBeforeCut r hmem) hle
      · simp only [List.mem_singleton] at hmem
        subst hmem
        exact Nat.lt_of_lt_of_le st.record.causal st.availLeNext
    · split
      · rename_i hle
        exact Nat.lt_of_lt_of_le (pv.recordsBeforeCut r hr) hle
      · exact pv.recordsBeforeCut r hr

/-! ## 3. Meta-agency moves, directional discovery, amortized dual proposals, and recurrent CEGIS -/

/-- Every admissible move competing under one long-run bankroll-growth objective in `Z*`
(North Star §2): venue/account acts, source/read-back acquisition, recurrent reasoning steps,
exact verification/proof calls, and model training or capacity growth. -/
inductive DeskMove (Scope : Type) where
  | venueAct (intent : Intent)
  | acquireSource (job : OpenJob)
  | reasonStep (scope : Scope) (stepIndex : Nat)
  | verifyWithExact (scope : Scope)
  | trainOrScaleModel (costAsset : Name .asset) (cost : ℚ)

/-- The three live discovery directions in `Z*` (North Star §2):
1. `newListing`: minute-one reach from a newly listed contract to every governing text, related
   contract across all venues/asset classes, and live feed before its first print;
2. `sourceArrival`: impact propagation from an arriving source/amendment/ruling to every exposure
   it touches across the universe;
3. `jointUniverse`: arbitrary-arity multi-claim configuration discovery, including forms never
   previously named. -/
inductive DiscoveryTrigger where
  | newListing (listing : Name .agreement) (terms : List Passage)
  | sourceArrival (version : SourceVersion)
  | jointUniverse (focus : List (Name .agreement))
  deriving DecidableEq

/-- Every exact-checkable primal or dual object `Z*` proposes to turn learned speed into
machine-checked bounds (North Star §2, Theorem 8.1). -/
inductive ProposalKind where
  | primalAndDual
  | adversarialMixture
  | fundingInvariant
  | custom (tag : String)
  deriving DecidableEq, Repr

/-- Recurrent test-time reasoning engine in `Z*` (North Star §2):
- Iterates `h_{t,k+1} = step(θ, z, q, h_{t,k}, lastFeedback)` at fixed `z` (never mutating `z`),
  holding unresolved alternatives explicitly in superposition inside `H`;
- Accepts `Option Feedback` from `exact`'s `CheckerVerdict` counterexamples in a closed test-time
  CEGIS loop;
- Halts provably when marginal funded `VoI` no longer exceeds elapsed latency/liquidity decay
  (`halt_sound`);
- Extracts typed primal, dual, adversarial-world, or funding-invariant proposals for `exact`. -/
structure RecurrentReasoner (Z Theta H Query Proposal Feedback : Type) where
  init : Theta → Z → Query → H
  step : Theta → Z → Query → H → Option Feedback → H
  marginalVoI : Theta → Z → Query → H → ℚ
  decayCost : Theta → Z → Query → H → ℚ
  shouldContinue : Theta → Z → Query → H → Bool
  extractProposal : Theta → Z → Query → H → ProposalKind × Proposal
  halt_sound : ∀ θ z q h,
    shouldContinue θ z q h = true ↔ decayCost θ z q h < marginalVoI θ z q h

/-- Run `RecurrentReasoner` across a finite sequence of test-time CEGIS feedback items at fixed
latent state `z`, halting immediately whenever `shouldContinue` turns `false`. -/
def RecurrentReasoner.runTrace {Z Theta H Query Proposal Feedback : Type}
    (R : RecurrentReasoner Z Theta H Query Proposal Feedback)
    (θ : Theta) (z : Z) (q : Query) (feedbacks : List (Option Feedback)) : H :=
  feedbacks.foldl
    (fun h fb => if R.shouldContinue θ z q h then R.step θ z q h fb else h)
    (R.init θ z q)

/-- **Optimal halting stops immediately when marginal VoI does not beat decay, and continues
whenever marginal VoI strictly beats decay (eliminating always-stop degenerate policies).** -/
theorem RecurrentReasoner.halts_when_voi_le_decay
    {Z Theta H Query Proposal Feedback : Type}
    (R : RecurrentReasoner Z Theta H Query Proposal Feedback)
    (θ : Theta) (z : Z) (q : Query) (h : H)
    (hle : R.marginalVoI θ z q h ≤ R.decayCost θ z q h) :
    R.shouldContinue θ z q h = false := by
  cases hc : R.shouldContinue θ z q h with
  | false => rfl
  | true =>
    have hlt := (R.halt_sound θ z q h).mp hc
    exact False.elim ((not_lt_of_ge hle) hlt)

theorem RecurrentReasoner.continues_when_voi_gt_decay
    {Z Theta H Query Proposal Feedback : Type}
    (R : RecurrentReasoner Z Theta H Query Proposal Feedback)
    (θ : Theta) (z : Z) (q : Query) (h : H)
    (hgt : R.decayCost θ z q h < R.marginalVoI θ z q h) :
    R.shouldContinue θ z q h = true :=
  (R.halt_sound θ z q h).mpr hgt

/-! ## 4. The full latent centre (`LatentSystem`) -/

/-- The canonical latent centre `Z*` realizing all semantic, predictive, reasoning, discovery,
meta-agency, and learning maps of North Star §2 & Plan §1.5 over authenticated permitted views
and an open polymorphic `QueryUniverse`:
- `assimilate`: encode an `AuthenticatedPermittedView` into `Z`;
- `step`: advance `Z` by one arrived `PermittedRecord`;
- `read`: non-disturbing readout returning `(nextState, QU.Answer q)` for any `q : QU.Query`;
- `predict`: action- and exogenous-branch-conditioned successor distribution `P_φ(z, π, u, δ)`;
- `reasoner`: recurrent superposition & test-time CEGIS reasoning engine with VoI-vs-decay halting;
- `discover`: three-direction discovery over `DiscoveryTrigger`;
- `continuationValue` & `moveValue`: unified bankroll-growth valuation over every `DeskMove`
  (trades, source acquisitions, reasoning steps, exact checks, and model training/scaling);
- `train`: continuous off-path co-training of weights `Theta` from permitted views (including
  interventional desk-action trajectories, determinations, and exact-core counterexamples). -/
structure LatentSystem
    (Z Theta : Type) (QU : QueryUniverse)
    (Exog Horizon PredDist Proposal Scope H Feedback : Type) where
  term : InformationTerm
  assimilate : Theta → AuthenticatedPermittedView → Z
  step : Theta → Z → PermittedRecord → Z
  read : Theta → Z → (q : QU.Query) → Z × QU.Answer q
  predict : Theta → Z → Policy → Exog → Horizon → PredDist
  reasoner : RecurrentReasoner Z Theta H QU.Query Proposal Feedback
  discover : Theta → Z → DiscoveryTrigger → List Scope
  continuationValue : Theta → Z → Policy → ℚ
  moveValue : Theta → Z → DeskMove Scope → ℚ
  train : Theta → AuthenticatedPermittedView → Theta

/-- Non-disturbance for open polymorphic reads: asking any `q : QU.Query` forks `z` and leaves
it identically unchanged. -/
def NonDisturbingPoly {Z : Type} {QU : QueryUniverse}
    (read : Z → (q : QU.Query) → Z × QU.Answer q) : Prop :=
  ∀ z q, (read z q).1 = z

/-- **Non-disturbing polymorphic reads commute identically.** -/
theorem nonDisturbingPoly_reads_commute {Z : Type} {QU : QueryUniverse}
    (read : Z → (q : QU.Query) → Z × QU.Answer q)
    (hnd : NonDisturbingPoly read)
    (z : Z) (q₁ q₂ : QU.Query) :
    let r₁ := read z q₁
    let r₁₂ := read r₁.1 q₂
    let r₂ := read z q₂
    let r₂₁ := read r₂.1 q₁
    r₁₂.1 = z ∧ r₂₁.1 = z ∧ r₁.2 = r₂₁.2 ∧ r₁₂.2 = r₂.2 := by
  intro r₁ r₁₂ r₂ r₂₁
  have h1 : r₁.1 = z := hnd z q₁
  have h2 : r₂.1 = z := hnd z q₂
  have h12 : r₁₂.1 = z := (hnd r₁.1 q₂).trans h1
  have h21 : r₂₁.1 = z := (hnd r₂.1 q₁).trans h2
  refine ⟨h12, h21, ?_, ?_⟩
  · show (read z q₁).2 = (read r₂.1 q₁).2
    rw [h2]
  · show (read r₁.1 q₂).2 = (read z q₂).2
    rw [h1]

/-- A `LatentSystem` respects permitted views when both `assimilate` and `train` depend strictly
on `(pv.term, pv.permittedRecords)` and never on barred records or raw tape cut gauge. -/
def RespectsPermittedView {Z Theta : Type} {QU : QueryUniverse}
    {Exog Horizon PredDist Proposal Scope H Feedback : Type}
    (L : LatentSystem Z Theta QU Exog Horizon PredDist Proposal Scope H Feedback) : Prop :=
  (∀ θ pv₁ pv₂, PermittedViewEquiv pv₁ pv₂ → L.assimilate θ pv₁ = L.assimilate θ pv₂) ∧
  (∀ θ pv₁ pv₂, PermittedViewEquiv pv₁ pv₂ → L.train θ pv₁ = L.train θ pv₂)

/-- **Permitted-information factoring across BOTH trained weights and inference readouts.**
Whenever two tapes have identical permitted projections under the active `InformationTerm`
(even if barred live RFQs differ in count, payload, or raw cut), both trained weights and every
polymorphic readout, continuation value, and move valuation are identical. -/
theorem permitted_factoring_implies_readout_and_weight_independence
    {Z Theta : Type} {QU : QueryUniverse}
    {Exog Horizon PredDist Proposal Scope H Feedback : Type}
    (L : LatentSystem Z Theta QU Exog Horizon PredDist Proposal Scope H Feedback)
    (hResp : RespectsPermittedView L)
    (θ₀ : Theta) (pv₁ pv₂ : AuthenticatedPermittedView)
    (hEq : PermittedViewEquiv pv₁ pv₂)
    (q : QU.Query) (mv : DeskMove Scope) :
    let θ₁ := L.train θ₀ pv₁
    let θ₂ := L.train θ₀ pv₂
    θ₁ = θ₂ ∧
    (L.read θ₁ (L.assimilate θ₁ pv₁) q).2 = (L.read θ₂ (L.assimilate θ₂ pv₂) q).2 ∧
    L.moveValue θ₁ (L.assimilate θ₁ pv₁) mv = L.moveValue θ₂ (L.assimilate θ₂ pv₂) mv := by
  intro θ₁ θ₂
  have hθ : θ₁ = θ₂ := hResp.2 θ₀ pv₁ pv₂ hEq
  have hz : L.assimilate θ₁ pv₁ = L.assimilate θ₂ pv₂ := by
    rw [hθ]
    exact hResp.1 θ₂ pv₁ pv₂ hEq
  refine ⟨hθ, ?_, ?_⟩
  · rw [hz, hθ]
  · rw [hz, hθ]

/-! ## 5. Explicit measurement scopes and the 5 realization equations -/

/-- Explicit scope on which a learned equation is measured (Plan §1.5: every figure names its
scope, reference, population, and units, because equality on a measured domain leaves unmeasured
reads free). -/
structure MeasuredScope (Q : Type) where
  scopeName : String
  asOfCut : Cut
  inScopeView : AuthenticatedPermittedView → Prop
  inScopeQuery : Q → Prop

/-- **Equation 1 (Measured update equivariance):** On every `(pv, st)` in `scope` whose step
matches `pv.term` and advances `cut`, stepping the assimilated state agrees with assimilating
`advancePermittedView pv st` within tolerance `tol` under state metric `distZ`. -/
def Eq1_MeasuredEquivariance {Z Theta : Type} {QU : QueryUniverse}
    {Exog Horizon PredDist Proposal Scope H Feedback Q : Type}
    (L : LatentSystem Z Theta QU Exog Horizon PredDist Proposal Scope H Feedback)
    (θ : Theta) (distZ : Z → Z → ℚ) (tol : ℚ) (scope : MeasuredScope Q) : Prop :=
  ∀ pv st, scope.inScopeView pv →
    pv.cut.next ≤ st.nextCut.next → st.record.term = pv.term →
    distZ (L.step θ (L.assimilate θ pv) st.record)
      (L.assimilate θ (advancePermittedView pv st)) ≤ tol

/-- **Equation 2 (Measured agreement of raw learned predictions against independent exact answers
and authority determinations):** On every `(pv, q)` in `scope`, the original raw learned readout
`(L.read θ (L.assimilate θ pv) q).2` (evaluated BEFORE exact precedence override) agrees with the
independent reference `exactAns pv q` within `tol`. -/
def Eq2_MeasuredFaithfulness {Z Theta : Type} {QU : QueryUniverse}
    {Exog Horizon PredDist Proposal Scope H Feedback : Type}
    (L : LatentSystem Z Theta QU Exog Horizon PredDist Proposal Scope H Feedback)
    (θ : Theta) (exactAns : AuthenticatedPermittedView → (q : QU.Query) → QU.Answer q)
    (distA : (q : QU.Query) → QU.Answer q → QU.Answer q → ℚ)
    (tol : ℚ) (scope : MeasuredScope QU.Query) : Prop :=
  ∀ pv q, scope.inScopeView pv → scope.inScopeQuery q →
    distA q (L.read θ (L.assimilate θ pv) q).2 (exactAns pv q) ≤ tol

/-- **Equation 3 (Two-sided funded bisimulation / value-equivalence quotient on `Z*`):**
Captures BOTH directions of `Z* = W / ~_{Q,T}` simultaneously:
1. **Sufficiency:** close latent states agree on continuation value across admissible policies;
2. **Consequential separation:** pairs separated in continuation value beyond `margin_val` (or by
   an `exact` counterexample) are separated in latent space by at least `margin_z > 0` (ruling out
   constant-encoder collapse);
3. **Gauge collapse:** behaviorally equivalent histories under `gaugeRel` (re-encoded tapes,
   permuted corpus binding arrival order, barred-record padding, dense-id renaming) collapse to
   latent distance `≤ tol_gauge` (ruling out vacuous raw-tape copies). -/
structure Eq3_FundedBisimulation {Z Theta : Type} {QU : QueryUniverse}
    {Exog Horizon PredDist Proposal Scope H Feedback Q : Type}
    (L : LatentSystem Z Theta QU Exog Horizon PredDist Proposal Scope H Feedback)
    (θ : Theta) (distZ : Z → Z → ℚ)
    (contValue : AuthenticatedPermittedView → Policy → ℚ)
    (gaugeRel : AuthenticatedPermittedView → AuthenticatedPermittedView → Prop)
    (δ_same tol_val margin_val margin_z tol_gauge : ℚ)
    (scope : MeasuredScope Q) : Prop where
  margin_z_pos : 0 < margin_z
  sufficiency : ∀ pv₁ pv₂ π,
    scope.inScopeView pv₁ → scope.inScopeView pv₂ →
    distZ (L.assimilate θ pv₁) (L.assimilate θ pv₂) ≤ δ_same →
    |contValue pv₁ π - contValue pv₂ π| ≤ tol_val
  consequentialSeparation : ∀ pv₁ pv₂ π,
    scope.inScopeView pv₁ → scope.inScopeView pv₂ →
    margin_val < |contValue pv₁ π - contValue pv₂ π| →
    margin_z ≤ distZ (L.assimilate θ pv₁) (L.assimilate θ pv₂)
  gaugeCollapse : ∀ pv₁ pv₂,
    scope.inScopeView pv₁ → scope.inScopeView pv₂ →
    gaugeRel pv₁ pv₂ →
    distZ (L.assimilate θ pv₁) (L.assimilate θ pv₂) ≤ tol_gauge

/-- **Wrong-system witness 1 (`Eq3`): a constant encoder fails consequential separation.** -/
theorem constant_encoder_fails_consequential_separation
    {Z Theta : Type} {QU : QueryUniverse}
    {Exog Horizon PredDist Proposal Scope H Feedback Q : Type}
    (L : LatentSystem Z Theta QU Exog Horizon PredDist Proposal Scope H Feedback)
    (θ : Theta) (distZ : Z → Z → ℚ)
    (hZeroSelf : ∀ z, distZ z z = 0)
    (hConst : ∃ z₀, ∀ pv, L.assimilate θ pv = z₀)
    (contValue : AuthenticatedPermittedView → Policy → ℚ)
    (gaugeRel : AuthenticatedPermittedView → AuthenticatedPermittedView → Prop)
    (δ_same tol_val margin_val margin_z tol_gauge : ℚ)
    (scope : MeasuredScope Q)
    (pv₁ pv₂ : AuthenticatedPermittedView) (π : Policy)
    (h1 : scope.inScopeView pv₁) (h2 : scope.inScopeView pv₂)
    (hSep : margin_val < |contValue pv₁ π - contValue pv₂ π|) :
    ¬ Eq3_FundedBisimulation L θ distZ contValue gaugeRel δ_same tol_val margin_val margin_z
        tol_gauge scope := by
  intro hBisim
  rcases hConst with ⟨z₀, hz₀⟩
  have hge := hBisim.consequentialSeparation pv₁ pv₂ π h1 h2 hSep
  rw [hz₀ pv₁, hz₀ pv₂, hZeroSelf z₀] at hge
  have hpos := hBisim.margin_z_pos
  linarith

/-- **Wrong-system witness 2 (`Eq3`): an injective raw-tape copy fails gauge collapse.** -/
theorem raw_tape_copy_fails_gauge_collapse
    {Z Theta : Type} {QU : QueryUniverse}
    {Exog Horizon PredDist Proposal Scope H Feedback Q : Type}
    (L : LatentSystem Z Theta QU Exog Horizon PredDist Proposal Scope H Feedback)
    (θ : Theta) (distZ : Z → Z → ℚ)
    (contValue : AuthenticatedPermittedView → Policy → ℚ)
    (gaugeRel : AuthenticatedPermittedView → AuthenticatedPermittedView → Prop)
    (δ_same tol_val margin_val margin_z : ℚ)
    (scope : MeasuredScope Q)
    (pv₁ pv₂ : AuthenticatedPermittedView)
    (h1 : scope.inScopeView pv₁) (h2 : scope.inScopeView pv₂)
    (hGauge : gaugeRel pv₁ pv₂)
    (hRetainsGauge : 0 < distZ (L.assimilate θ pv₁) (L.assimilate θ pv₂)) :
    ¬ Eq3_FundedBisimulation L θ distZ contValue gaugeRel δ_same tol_val margin_val margin_z
        0 scope := by
  intro hBisim
  have hle := hBisim.gaugeCollapse pv₁ pv₂ h1 h2 hGauge
  linarith

/-- **Equation 4 (Corpus set invariance, causal stream filter, and minute-one semantic
initialization):**
1. Source bindings form a permutation-invariant set keyed by writer-scoped `SourceVersion`
   (keeping independent authority/validity/withdrawal even when two bindings carry identical bytes);
2. Stream states advance causally by filter updates over stream events;
3. Newly listed contracts initialize directly from their semantic meaning (`CorpusState ×
   StreamState → SubjectState`) before the first trade prints (`initSubjectFromMeaning`). -/
structure Eq4_CorpusSetAndStreamFilter
    (CorpusState StreamState StreamEvent SubjectState : Type) where
  encodeCorpus : List SourceVersion → CorpusState
  corpusPermInvariant : ∀ s₁ s₂, List.Perm s₁ s₂ → encodeCorpus s₁ = encodeCorpus s₂
  initStream : StreamState
  filterStep : StreamState → StreamEvent → StreamState
  initSubjectFromMeaning : CorpusState → StreamState → SourceVersion → SubjectState

/-- **Distinct writer-scoped source bindings with identical byte payloads remain distinct.** -/
theorem distinct_bindings_same_payload_stay_independent
    (s₁ s₂ : Name .source) (d : Digest) (hne : s₁ ≠ s₂) :
    (SourceVersion.mk s₁ d) ≠ (SourceVersion.mk s₂ d) := by
  intro heq
  exact hne (congrArg SourceVersion.source heq)

/-- **Equation 5 (Finite collision-checked payload store & non-disturbing forking read):**
1. Exact byte recovery holds strictly over the finite `admittedBlobs` stored in the content-addressed
   `PayloadStore` (with collision-freedom checked explicitly on admission — never claiming universal
   injectivity of 256-bit hashes over all infinite byte strings);
2. Asking any polymorphic query via `L.read θ` leaves `z` identically unchanged. -/
structure Eq5_AddressableBytesAndForkRead
    {Z Theta : Type} {QU : QueryUniverse}
    {Exog Horizon PredDist Proposal Scope H Feedback : Type}
    (L : LatentSystem Z Theta QU Exog Horizon PredDist Proposal Scope H Feedback)
    (θ : Theta) (SourceState Bytes : Type) where
  digestOf : Bytes → Digest
  compress : Bytes → SourceState
  admittedBlobs : List Bytes
  collisionFreeOnAdmitted :
    ∀ b₁ ∈ admittedBlobs, ∀ b₂ ∈ admittedBlobs, digestOf b₁ = digestOf b₂ → b₁ = b₂
  fetchByDigest : Digest → Option Bytes
  bytesAddressable : ∀ b ∈ admittedBlobs, fetchByDigest (digestOf b) = some b
  readNonDisturbing : NonDisturbingPoly (L.read θ)

/-! ## 6. Boundary with the exact core: checked-enclosure precedence and 3-way verdict -/

/-- Governed answer boundary (Plan §1.5, closing `sierra-centre-3a26ad9c.md` §2):
- When the exact core establishes `a`, `a` governs unconditionally (`exact a`), while the raw
  learned prediction remains separately scoreable;
- When the exact core leaves the query open, a learned answer enters ONLY with a checked proof
  that it lies inside the exact `enclosure` (`withinEnclosure a hIn`); any learned value outside
  the exact enclosure is rejected (`rejectedOutsideEnclosure`). -/
inductive GovernedAnswer {Ans : Type} (enclosure : Ans → Prop) where
  | exact (a : Ans)
  | withinEnclosure (a : Ans) (hIn : enclosure a)
  | rejectedOutsideEnclosure

/-- **Which side governs (Plan §1.5):** Exact governs where established; on an open query, a
learned answer is admitted iff it lies inside the exact `enclosure`. No question has two governing
answers and no unconstrained learned value leaks past an exact enclosure. -/
def governingAnswer {Ans : Type} (enclosure : Ans → Prop) [DecidablePred enclosure]
    (exactOpt : Option Ans) (learnedAns : Ans) : GovernedAnswer enclosure :=
  match exactOpt with
  | some a => .exact a
  | none =>
    if h : enclosure learnedAns then .withinEnclosure learnedAns h
    else .rejectedOutsideEnclosure

theorem exact_governs_over_learned {Ans : Type} (enclosure : Ans → Prop) [DecidablePred enclosure]
    (a learned : Ans) :
    governingAnswer enclosure (some a) learned = .exact a :=
  rfl

theorem learned_outside_enclosure_rejected {Ans : Type}
    (enclosure : Ans → Prop) [DecidablePred enclosure]
    (learned : Ans) (hOut : ¬ enclosure learned) :
    governingAnswer enclosure none learned = .rejectedOutsideEnclosure := by
  simp [governingAnswer, hOut]

/-- Positive MECE 3-way verdict returned by the exact checker on a proposal from `Z*` (Plan §1.5):
- `established cert`: the claim is proved and recorded with its authenticated certificate;
- `refuted witness violated`: an admissible counterexample history `witness ∈ Γ(view, cs)` violates
  `claim`, returning directly to `Z*`'s test-time CEGIS loop and training supervision;
- `rejected reason work`: this submission failed to check, establishes NOTHING about `claim`, and
  names the concrete acquisition or proof jobs (`work : List OpenJob`) required to advance. -/
inductive CheckerVerdict (ScopeVal : Type) (view : View) (cs : List Constraint)
    (claim : History → Prop) where
  | established (cert : Certificate ScopeVal)
      (sameView : cert.view = view)
      (sameConstraints : cert.constraints = cs)
      (matchesClaim : ∀ h, cert.wholeClaim h → claim h)
  | refuted (witness : History)
      (admissible : witness ∈ admittedBy view cs)
      (violated : ¬ claim witness)
  | rejected (reason : String) (work : List OpenJob)

/-- A `refuted` verdict strictly rules out universal satisfaction of `claim` over `Γ(view, cs)`. -/
theorem refuted_rules_out_universal {ScopeVal : Type} {view : View} {cs : List Constraint}
    {claim : History → Prop}
    (v : CheckerVerdict ScopeVal view cs claim)
    (hRef : ∃ w hw hnv, v = .refuted w hw hnv) :
    ¬ (∀ h ∈ admittedBy view cs, claim h) := by
  rcases hRef with ⟨w, hw, hnv, _⟩
  intro hall
  exact hnv (hall w hw)

/-! ## 7. Proof gate: `S1.Realization` requires universal proof, not finite measurement -/

/-- A `LatentSystem` earns a term of `S1.Realization` over `(AuthenticatedPermittedView,
PermittedStep, advancePermittedView)` ONLY when universal exact equivariance and universal exact
faithfulness hold across every permitted view, step, and query in `QU` (Plan §1.5). -/
def latentExactRealization {Z Theta : Type} {QU : QueryUniverse}
    {Exog Horizon PredDist Proposal Scope H Feedback : Type}
    (L : LatentSystem Z Theta QU Exog Horizon PredDist Proposal Scope H Feedback) (θ : Theta)
    (obs : QU.Query → AuthenticatedPermittedView → Sigma QU.Answer)
    (hEquiv : ∀ pv st,
      L.assimilate θ (advancePermittedView pv st) =
      L.step θ (L.assimilate θ pv) st.record)
    (hFaith : ∀ q pv,
      (⟨q, (L.read θ (L.assimilate θ pv) q).2⟩ : Sigma QU.Answer) = obs q pv) :
    S1.Realization advancePermittedView obs where
  Z := { z : Z // ∃ pv : AuthenticatedPermittedView, L.assimilate θ pv = z }
  encode := fun pv => ⟨L.assimilate θ pv, ⟨pv, rfl⟩⟩
  stepZ := fun ⟨z, hz⟩ st =>
    ⟨L.step θ z st.record, by
      rcases hz with ⟨pv, rfl⟩
      exact ⟨advancePermittedView pv st, hEquiv pv st⟩⟩
  readZ := fun q ⟨z, _⟩ => ⟨q, (L.read θ z q).2⟩
  surj := fun ⟨z, hz⟩ => by
    rcases hz with ⟨pv, rfl⟩
    exact ⟨pv, rfl⟩
  equivariant := fun pv st => by
    apply Subtype.ext
    exact hEquiv pv st
  faithful := fun q pv => hFaith q pv

/-- **Wrong-system witness (Plan §1.5):** Exact agreement with the reference answer across every
`(pv, question)` inside a measured scope leaves any untested `(pv₀, q₀)` outside that scope
completely free to disagree. Every measured figure therefore names its scope. -/
theorem measured_agreement_is_not_global_proof
    {Q : Type}
    (scope : MeasuredScope Q)
    (reference : AuthenticatedPermittedView → Q → Bool)
    (pv₀ : AuthenticatedPermittedView) (q₀ : Q)
    (hOutside : ¬ (scope.inScopeView pv₀ ∧ scope.inScopeQuery q₀)) :
    ∃ candidate : AuthenticatedPermittedView → Q → Bool,
      (∀ pv q, scope.inScopeView pv → scope.inScopeQuery q → candidate pv q = reference pv q) ∧
      candidate pv₀ q₀ ≠ reference pv₀ q₀ := by
  classical
  obtain ⟨cand, hAgree, hNe⟩ :=
    Witnesses.measuredAgreementLeavesUntestedReadFree
      (fun pv q => scope.inScopeView pv ∧ scope.inScopeQuery q)
      reference pv₀ q₀ hOutside
  exact ⟨cand, fun pv q hp hq => hAgree pv q ⟨hp, hq⟩, hNe⟩

end Realization
end SemArb
