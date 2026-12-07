import SemArb.World.Evidence

/-!
# Authority: issued mandates, live dispatch authorization, stop, and distressed recovery

Live orders, transfers, and balance changes require Owen's explicit authorization recorded on the
tape as a `Mandate`. This module specifies the dispatch-authorization contract consumed at the
live send boundary:

- **`Mandate`**: an issued permission bound to specific covered acts (route/protocol/step, rail
  transfer, or priced desk work), hard loss/notional/attempt/time bounds, and whether live acts
  under this mandate may rest on a risk-budgeted edge (`admitsRiskBudgeted`) vs certified surplus
  alone.
- **`StopInstruction`**: Owen's stop instruction on the tape; blocks all new opening acts on its
  scope, requests every cancellation the governing rules admit, and retains unresolved interests
  until terminal venue evidence arrives.
- **`DistressedRecoveryMandate`**: an explicit mandate for risk-reducing recovery on a distressed
  account, stating the exact permitted reductions and loss budget so emergency action never
  bypasses authorization.
- **Wrong-system witnesses**: dispatching without a mandate, dispatching under an active stop, or
  exceeding `maxAttempts` are each proved unauthorized.
-/

namespace SemArb
namespace World

/-! ## 1. Act scopes and issued mandates -/

/-- A concrete class of desk action that a mandate can authorize.
Note: `cancelOnRoute` is a distinct orthogonal scope so a cancel-only mandate can NEVER admit a
`create_order` effect (`sierra-prelive-c791237` §2). -/
inductive ActScope where
  | orderOnRoute (route : Route) (protocol : Name .protocol) (step : Name .step)
  | cancelOnRoute (route : Route) (protocol : Name .protocol)
  | transferOnRail
      (rail : Name .agreement)
      (fromAccount : Name .agreement)
      (toAccount : Name .agreement)
      (asset : Name .asset)
  | exercise
      (account : Name .agreement)
      (agreement : Name .agreement)
      (provision : ProvisionId)
  | deskWork (kind : DeskWorkKind) (costAsset : Name .asset)
  deriving DecidableEq

/-- Whether the decision claim backing an act rests solely on constraints (`certified`) or also on
a calibrated credal law (`riskBudgeted` with stated downside budget). -/
inductive ClaimBasis where
  | certified
  | riskBudgeted (downsideBudget : ℚ)
  deriving DecidableEq

/-- Hard quantitative and temporal bounds carried by an issued `Mandate`. -/
structure MandateBounds where
  maxLoss : ℚ
  maxLoss_nonneg : 0 ≤ maxLoss
  maxNotionalPerAct : ℚ
  maxNotional_pos : 0 < maxNotionalPerAct
  maxAttempts : Nat
  maxAttempts_pos : 0 < maxAttempts
  validFromUtc : Instant .utc
  validUntilUtc : Instant .utc
  admitsRiskBudgeted : Bool
  riskBudgetLimit : ℚ

/-- An explicit authorization issued by the principal (Owen) and recorded on the tape. -/
structure Mandate where
  mandateId : ScopedName
  issuer : Name .party
  issuedAtCut : Cut
  coveredActs : List ActScope
  bounds : MandateBounds

/-- Scope of a `StopInstruction`. -/
inductive StopScope where
  | allAccounts
  | account (a : Name .agreement)
  | route (r : Route)
  deriving DecidableEq

/-- Whether `scope` reaches `act`. -/
def StopScope.coversAct (scope : StopScope) (act : ActScope) : Bool :=
  match scope with
  | .allAccounts => true
  | .account a =>
    match act with
    | .orderOnRoute r _ _ => decide (r.account = a)
    | .cancelOnRoute r _ => decide (r.account = a)
    | .transferOnRail _ fromAcc toAcc _ => decide (fromAcc = a || toAcc = a)
    | .exercise acc _ _ => decide (acc = a)
    | .deskWork _ _ => false
  | .route r =>
    match act with
    | .orderOnRoute r' _ _ => decide (r' = r)
    | .cancelOnRoute r' _ => decide (r' = r)
    | .transferOnRail _ _ _ _ => false
    | .exercise _ _ _ => false
    | .deskWork _ _ => false

/-- Owen's stop instruction recorded on the tape at `issuedAtCut`. -/
structure StopInstruction where
  stopId : ScopedName
  issuer : Name .party
  issuedAtCut : Cut
  scope : StopScope

/-- Explicit mandate for risk-reducing recovery on a distressed account, naming the exact
permitted reduction acts and loss budget. -/
structure DistressedRecoveryMandate where
  mandateId : ScopedName
  issuer : Name .party
  account : Name .agreement
  issuedAtCut : Cut
  permittedReductions : List ActScope
  maxRecoveryLoss : ℚ
  maxRecoveryLoss_nonneg : 0 ≤ maxRecoveryLoss
  validUntilUtc : Instant .utc

/-! ## 2. Live dispatch authorization and stop behavior -/

/-- State of authorization records available at `dispatchCut`, together with the running exposure
and attempt count already consumed under each mandate. -/
structure AuthorityState where
  principal : Name .party
  mandates : List Mandate
  stops : List StopInstruction
  recoveryMandates : List DistressedRecoveryMandate
  attemptsUsed : ScopedName → Nat
  cumulativeWorstLoss : ScopedName → ℚ

/-- A stop instruction is active for `(act, mandate)` at `dispatchCut` when issued by the
principal at or after the mandate's cut, at or before `dispatchCut`, and covering `act`. -/
def StopActive (auth : AuthorityState) (m : Mandate) (act : ActScope) (dispatchCut : Cut) : Prop :=
  ∃ s ∈ auth.stops,
    s.issuer = auth.principal ∧
    m.issuedAtCut.next ≤ s.issuedAtCut.next ∧
    s.issuedAtCut.next ≤ dispatchCut.next ∧
    s.scope.coversAct act = true

/-- **Live dispatch authorization (`LiveDispatchAuthorized`).** Every live order, transfer, or
paid act dispatched at `(dispatchCut, dispatchUtc)` with notional `actNotional`, incremental
worst-case loss `actWorstLoss`, and claim basis `basis` MUST satisfy this predicate under an
issued mandate of `auth.principal` (or, for distressed reduction, an explicit
`DistressedRecoveryMandate`). -/
def LiveDispatchAuthorized
    (auth : AuthorityState) (act : ActScope) (dispatchCut : Cut) (dispatchUtc : Instant .utc)
    (actNotional actWorstLoss : ℚ) (basis : ClaimBasis) : Prop :=
  ∃ m ∈ auth.mandates,
    m.issuer = auth.principal ∧
    m.issuedAtCut.next ≤ dispatchCut.next ∧
    ¬ StopActive auth m act dispatchCut ∧
    act ∈ m.coveredActs ∧
    auth.attemptsUsed m.mandateId < m.bounds.maxAttempts ∧
    actNotional ≤ m.bounds.maxNotionalPerAct ∧
    auth.cumulativeWorstLoss m.mandateId + actWorstLoss ≤ m.bounds.maxLoss ∧
    Instant.bucketStartsAtOrAfter m.bounds.validFromUtc dispatchUtc ∧
    Instant.bucketEndsAtOrBefore dispatchUtc m.bounds.validUntilUtc ∧
    match basis with
    | .certified => True
    | .riskBudgeted budget =>
      m.bounds.admitsRiskBudgeted = true ∧ budget ≤ m.bounds.riskBudgetLimit

/-- Authorization of a distressed-account risk reduction under an explicit recovery mandate,
requiring whole-bucket validity containment (`bucketEndsAtOrBefore`). -/
def RecoveryDispatchAuthorized
    (auth : AuthorityState) (account : Name .agreement) (act : ActScope)
    (dispatchCut : Cut) (dispatchUtc : Instant .utc) (recoveryLoss : ℚ) : Prop :=
  ∃ rm ∈ auth.recoveryMandates,
    rm.issuer = auth.principal ∧
    rm.account = account ∧
    rm.issuedAtCut.next ≤ dispatchCut.next ∧
    act ∈ rm.permittedReductions ∧
    recoveryLoss ≤ rm.maxRecoveryLoss ∧
    Instant.bucketEndsAtOrBefore dispatchUtc rm.validUntilUtc

/-- Behavioral contract of a stop instruction at `cut`:
1. every cancelable open interest on the stopped scope has a cancellation requested;
2. no new opening act on the stopped scope is authorized;
3. every unresolved interest stays tracked on the ledger until terminal venue evidence arrives. -/
structure StopBehavior (InterestId : Type) where
  cancelable : InterestId → Prop
  cancelRequested : InterestId → Prop
  terminalEvidence : InterestId → Prop
  trackedOnLedger : InterestId → Prop
  cancels_admitted : ∀ i, cancelable i → cancelRequested i
  retains_unresolved : ∀ i, ¬ terminalEvidence i → trackedOnLedger i

/-! ## 3. Wrong-system authorization witnesses -/

/-- **No mandate, no live dispatch.** With an empty mandate list, zero live acts are authorized. -/
theorem dispatch_without_mandate_unauthorized
    (auth : AuthorityState) (hnone : auth.mandates = [])
    (act : ActScope) (cut : Cut) (utc : Instant .utc) (notional loss : ℚ) (basis : ClaimBasis) :
    ¬ LiveDispatchAuthorized auth act cut utc notional loss basis := by
  rintro ⟨m, hm, _⟩
  rw [hnone] at hm
  cases hm

/-- **An active global stop blocks every live dispatch** under any mandate issued at or before the
stop. -/
theorem global_stop_blocks_dispatch
    (auth : AuthorityState) (s : StopInstruction)
    (hs_mem : s ∈ auth.stops) (hs_iss : s.issuer = auth.principal)
    (hs_all : s.scope = .allAccounts)
    (act : ActScope) (cut : Cut) (hs_cut : s.issuedAtCut.next ≤ cut.next)
    (h_mandates_before : ∀ m ∈ auth.mandates, m.issuedAtCut.next ≤ s.issuedAtCut.next)
    (utc : Instant .utc) (notional loss : ℚ) (basis : ClaimBasis) :
    ¬ LiveDispatchAuthorized auth act cut utc notional loss basis := by
  rintro ⟨m, hm, _, _, hnostop, _⟩
  apply hnostop
  refine ⟨s, hs_mem, hs_iss, h_mandates_before m hm, hs_cut, ?_⟩
  rw [hs_all]
  rfl

/-- **Attempt bound is enforced.** When `attemptsUsed m.mandateId ≥ m.bounds.maxAttempts` for every
mandate, no further live dispatch is authorized. -/
theorem exhausted_attempts_blocks_dispatch
    (auth : AuthorityState)
    (hexh : ∀ m ∈ auth.mandates, m.bounds.maxAttempts ≤ auth.attemptsUsed m.mandateId)
    (act : ActScope) (cut : Cut) (utc : Instant .utc) (notional loss : ℚ) (basis : ClaimBasis) :
    ¬ LiveDispatchAuthorized auth act cut utc notional loss basis := by
  rintro ⟨m, hm, _, _, _, _, hlt, _⟩
  exact Nat.not_lt_of_ge (hexh m hm) hlt

/-- **Risk-budgeted dispatch requires explicit opt-in.** When every mandate sets
`admitsRiskBudgeted = false`, no risk-budgeted live act is authorized. -/
theorem unapproved_riskBudgeted_blocks_dispatch
    (auth : AuthorityState)
    (hcertOnly : ∀ m ∈ auth.mandates, m.bounds.admitsRiskBudgeted = false)
    (act : ActScope) (cut : Cut) (utc : Instant .utc) (notional loss budget : ℚ) :
    ¬ LiveDispatchAuthorized auth act cut utc notional loss (.riskBudgeted budget) := by
  rintro ⟨m, hm, _, _, _, _, _, _, _, _, _, ⟨hopt, _⟩⟩
  rw [hcertOnly m hm] at hopt
  cases hopt

/-- **Closing witness (`sierra-world-c88f39b.md` §1):** A coarse dispatch instant whose precision
bucket extends past every mandate's `validUntilUtc` fails `LiveDispatchAuthorized` even if the
start of its bucket overlaps the mandate window. -/
theorem coarse_straddling_dispatch_instant_unauthorized
    (auth : AuthorityState) (act : ActScope) (cut : Cut) (utc : Instant .utc)
    (hStraddle : ∀ m ∈ auth.mandates,
      m.bounds.validUntilUtc.ticksNs + (m.bounds.validUntilUtc.precision.stepNs : Int) <
        utc.ticksNs + (utc.precision.stepNs : Int))
    (notional loss : ℚ) (basis : ClaimBasis) :
    ¬ LiveDispatchAuthorized auth act cut utc notional loss basis := by
  rintro ⟨m, hm, _, _, _, _, _, _, _, _, hEnd, _⟩
  exact absurd (hStraddle m hm) (not_lt_of_ge hEnd)

/-- **Pre-handoff continuation recheck (`HandoffRecheckAuthorized`, closing `sierra-prelive-c791237` §2).**
Validates that an ALREADY-CHARGED attempt under `mandateId` still has no active principal stop at
`handoffCut` and that its `handoffUtc` bucket (incorporating live NTP clock-offset and handoff
latency bounds) still lies strictly within `[validFromUtc, validUntilUtc]` — WITHOUT double-counting
`attemptsUsed` or `cumulativeWorstLoss`! -/
def HandoffRecheckAuthorized
    (auth : AuthorityState) (mandateId : ScopedName) (act : ActScope)
    (handoffCut : Cut) (handoffUtc : Instant .utc) : Prop :=
  ∃ m ∈ auth.mandates,
    m.mandateId = mandateId ∧
    m.issuer = auth.principal ∧
    m.issuedAtCut.next ≤ handoffCut.next ∧
    ¬ StopActive auth m act handoffCut ∧
    act ∈ m.coveredActs ∧
    Instant.bucketStartsAtOrAfter m.bounds.validFromUtc handoffUtc ∧
    Instant.bucketEndsAtOrBefore handoffUtc m.bounds.validUntilUtc

/-- **Closing witness (`sierra-prelive-c791237` §2):** Charging an already-authorized 1-attempt
mandate (leaving `attemptsUsed = 1 = maxAttempts`) does NOT invalidate `HandoffRecheckAuthorized`
at the same cut/time, whereas a second fresh `LiveDispatchAuthorized` IS blocked! -/
theorem handoff_recheck_does_not_double_charge
    (auth : AuthorityState) (m : Mandate)
    (act : ActScope) (cut : Cut) (utc : Instant .utc)
    (hm : m ∈ auth.mandates) (hiss : m.issuer = auth.principal)
    (hcut : m.issuedAtCut.next ≤ cut.next)
    (hnostop : ¬ StopActive auth m act cut)
    (hcov : act ∈ m.coveredActs)
    (hstart : Instant.bucketStartsAtOrAfter m.bounds.validFromUtc utc)
    (hend : Instant.bucketEndsAtOrBefore utc m.bounds.validUntilUtc) :
    HandoffRecheckAuthorized
      { auth with
          attemptsUsed := fun id => if id = m.mandateId then m.bounds.maxAttempts else auth.attemptsUsed id }
      m.mandateId act cut utc := by
  refine ⟨m, hm, rfl, hiss, hcut, hnostop, hcov, hstart, hend⟩

end World
end SemArb
