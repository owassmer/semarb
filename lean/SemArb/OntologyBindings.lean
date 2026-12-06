import SemArb.Ontology
import SemArb.Epistemic
import SemArb.AsynchronousExecution
import SemArb.CollateralNetwork
import SemArb.FundedGrowth
import SemArb.CapacityComboVoI
import SemArb.PublicationSeam

/-!
# Bindings: the pillars' hypotheses, stated on the schema

A pillar's theorem is proved over type variables and assumes a rule of a stated form. A binding
names that form as a property of the world's own rule, and restates the theorem on it, so the
hypothesis is one statement the register can hold evidence for.

| Pillar | The rule the world has | The form the theorem assumes | Binding |
|---|---|---|---|
| `CollateralNetwork` | The pools' admission rule | A plan is admitted exactly when its charge fits each budget | `LinearAdmission`, `collateral_duality_under_linear_admission` |
| `CollateralNetwork` | A transfer's lifecycle and the action's key | Keys are action keys, nodes are pools | `transferStateOf`, `transfer_takes_effect_once` |
| `FundedGrowth` | A pool's maintenance rule | The worst settlement liability over a recognized family | `SettlementFamilyMaintenance`, `maintenance_of_exclusive_shorts` |
| `FundedGrowth` | A pool's admission rule | An order's standalone need against cash | `PrefillAdmission`, `tranches_admitted_single_shot_refused` |
| `CapacityComboVoI` | A pool's rule for a funded state | Eligibility by originating event | `OriginatingEventRule`, `capacity_under_originating_event_rule` |
| `PublicationSeam` | A constraint's stratum, trace, and scope | The seam's admission certificate | `Constraint.holdsFor`, `constraint_version_binding` |
| `Epistemic` | A bound on a completion within `[0, 1]` | The payout interval of the settlement theorems | `Interval.toPayout`, `Interval.toPayout_admits` |
| `AsynchronousExecution` | A bound on the quantity of an interest filled | The fill interval of a pending order | `Interval.toFill` |
| `FundedGrowth`, `EndogenousGrowth` | A set of laws over the cells of a discretization | A polytope of laws, and the Kullback–Leibler ball of the e-process theorem | `LawSet.contains`, `holdsLaw` |

The strata themselves are one declaration: `PublicationSeam.S1ProvenanceStratum` is
`Ontology.Stratum`.
-/

namespace SemArb
namespace Ontology

open scoped BigOperators

/-! ## CollateralNetwork -/

section Collateral

variable {Sc V : Type*} [Fintype Sc] [Fintype V] [DecidableEq V]

/-- What a plan charges each pool: the lockups of its levels, weighted by the fractions
submitted. -/
def planCharge (levels : List (CollateralFillLevel Sc V)) (u : List ℝ) : V → ℝ :=
  fun w => (List.zipWith (fun L x => L.lockup w * x) levels u).sum

/-- The form of admission rule under which the collateral duality speaks for a set of pools: a
plan is admitted exactly when what it charges each pool fits that pool's budget. -/
def LinearAdmission (admits : (V → ℝ) → Prop) (B : V → ℝ) : Prop :=
  ∀ charge : V → ℝ, admits charge ↔ ∀ w, charge w ≤ B w

/-- `unified_nonAtomic_collateral_strong_duality`, with pools at instants as its nodes and the
pools' own admission rule in place of the budget rows. -/
theorem collateral_duality_under_linear_admission
    (admits : (V → ℝ) → Prop) (B : V → ℝ) (hadmit : LinearAdmission admits B)
    (laws : Set (Sc → ℝ)) (hnonempty : laws.Nonempty)
    (hconv : ∀ P ∈ laws, ∀ Q ∈ laws, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (fun s => t * P s + (1 - t) * Q s) ∈ laws)
    (levels : List (CollateralFillLevel Sc V)) (v : ℝ) :
    (∀ P : laws, ∀ lam : {l : V → ℝ // ∀ w, 0 ≤ l w},
      v ≤ (∑ w : V, lam.val w * B w) +
          (levels.map (fun L =>
            max 0 (scenExp P.val L.toFillCoupledLevel.netProfit -
              ∑ w : V, lam.val w * L.lockup w))).sum) ↔
    ∃ u : List ℝ,
      List.Forall₂ (fun (_ : CollateralFillLevel Sc V) x => x ∈ Set.Icc (0 : ℝ) 1) levels u ∧
      admits (planCharge levels u) ∧
      (∀ P : laws, v ≤ (List.zipWith
        (fun L x => scenExp P.val L.toFillCoupledLevel.netProfit * x) levels u).sum) := by
  refine (unified_nonAtomic_collateral_strong_duality laws hnonempty hconv B levels v).trans ?_
  constructor
  · rintro ⟨u, hu, hfit, hval⟩
    exact ⟨u, hu, (hadmit (planCharge levels u)).mpr hfit, hval⟩
  · rintro ⟨u, hu, hadm, hval⟩
    exact ⟨u, hu, (hadmit (planCharge levels u)).mp hadm, hval⟩

end Collateral

/-- The three states the treasury theorems assume of a rail's protocol. A rail's own states are
rows of its protocol; a binding of a rail names which of its states are these. -/
inductive TreasuryPhase where
  | inTransit
  | settled
  | returned
  deriving DecidableEq, Repr

/-- The phase of the transfer a treasury escrow entry records. An absent entry is a key with
its transfer still to come. -/
def transferStateOf : EscrowStatus → Option TreasuryPhase
  | .absent => none
  | .inTransit _ _ _ _ => some .inTransit
  | .settled _ _ _ _ => some .settled
  | .refunded _ _ _ _ => some .returned

/-- **An action takes effect once.** With pools as the treasury's nodes and action keys as its
transfer keys, initiating a transfer twice under one key leaves the treasury as the first
initiation left it. -/
theorem transfer_takes_effect_once {Pool : Type*} [DecidableEq Pool]
    (T : TreasuryState Pool (Name .occurrence)) (key : Name .occurrence) (src dst : Pool)
    (srcId dstId : ℕ)
    (amount fee : ℝ) :
    initiateTransfer (initiateTransfer T key src dst srcId dstId amount fee)
        key src dst srcId dstId amount fee =
      initiateTransfer T key src dst srcId dstId amount fee :=
  treasury_initiate_idempotent T key src dst srcId dstId amount fee

/-! ## FundedGrowth -/

section Maintenance

/-- The settlement family of `n` mutually exclusive outcomes: exactly one pays. -/
noncomputable def exclusiveFamily (n : ℕ) : Finset (Fin n → ℝ) :=
  Finset.univ.image (fun (k : Fin n) (i : Fin n) => if i = k then (1 : ℝ) else 0)

theorem exclusiveFamily_nonempty {n : ℕ} (hn : 0 < n) : (exclusiveFamily n).Nonempty :=
  ⟨_, Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩⟩

/-- The form of maintenance rule under which the margin theorems speak for a pool: the keeper
requires the worst settlement liability over a family of settlements it recognizes. -/
def SettlementFamilyMaintenance {n : ℕ} (required : (Fin n → ℝ) → ℝ)
    (Y : Finset (Fin n → ℝ)) (hY : Y.Nonempty) : Prop :=
  ∀ q, required q = portfolioMargin Y hY q

/-- `mutually_exclusive_margin_exact`, on a pool whose keeper recognizes the exclusive family:
shorts of sizes `s` require the largest of them. -/
theorem maintenance_of_exclusive_shorts {n : ℕ} (hn : 0 < n)
    (required : (Fin n → ℝ) → ℝ)
    (hrule : SettlementFamilyMaintenance required (exclusiveFamily n)
      (exclusiveFamily_nonempty hn))
    (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) :
    required (fun i => -s i) = Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ s := by
  have h := hrule (fun i => -s i)
  rw [h]
  exact mutually_exclusive_margin_exact hn s hs

end Maintenance

/-- The form of admission rule under which the tranche theorem speaks for a pool: the keeper
admits an order exactly when its standalone need fits the cash, with zero credit for the relief
the fill brings. -/
def PrefillAdmission (admits : ℝ → ℝ → Prop) : Prop :=
  ∀ cash need : ℝ, admits cash need ↔ need ≤ cash

/-- `tranche_chunked_recycling_breakthrough`, on a pool with that admission rule: the single
order is refused, and every tranche of the sequence is admitted. -/
theorem tranches_admitted_single_shot_refused (admits : ℝ → ℝ → Prop)
    (hrule : PrefillAdmission admits) (B₀ a b : ℝ)
    (hB₀ : 0 < B₀) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    (∀ Q : ℝ, B₀ < Q * (a + (1 - b)) → ¬ admits B₀ (Q * (a + (1 - b)))) ∧
    (∀ k : ℕ, admits (trancheBP B₀ a b k)
      ((trancheBP B₀ a b k / (a + (1 - b))) * (a + (1 - b)))) := by
  have h := tranche_chunked_recycling_breakthrough B₀ a b 0 hB₀ ha hab hb
  obtain ⟨h1, -, h3⟩ := h
  exact ⟨fun Q hQ hadm => h1 Q hQ ((hrule _ _).mp hadm), fun k => (hrule _ _).mpr (h3 k).1⟩

/-! ## CapacityComboVoI -/

section Eligibility

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The form of rule under which the capacity theorem speaks for a pool: the keeper holds a
state funded exactly when depth is respected and the buying power eligible for each event, the
total cash less that event's own returned collateral, is nonnegative. -/
def OriginatingEventRule (funded : (E → ℝ) → Prop) (B0 : ℝ) (G : E → ℝ → ℝ) (r D : E → ℝ) :
    Prop :=
  ∀ q, funded q ↔ IsFundedMultiEventState B0 G r D q

omit [DecidableEq E] in
/-- `capacityMap_unique_fixed_point_and_upper_bound`, on a pool with that rule: one positive
fixed point of the capacity map bounds the cash of every state the keeper holds funded. -/
theorem capacity_under_originating_event_rule (funded : (E → ℝ) → Prop)
    (B0 : ℝ) (G : E → ℝ → ℝ) (r D : E → ℝ) (hrule : OriginatingEventRule funded B0 G r D)
    (hB0 : 0 < B0) (hD : ∀ e, 0 ≤ D e) (hr : ∀ e, 0 < r e)
    (hG0 : ∀ e, G e 0 = 0)
    (hG_cont : ∀ e, ContinuousOn (G e) (Set.Ici 0))
    (hG_mono : ∀ e, MonotoneOn (G e) (Set.Ici 0))
    (hG_conc : ∀ e, ConcaveOn ℝ (Set.Ici 0) (G e)) :
    ∃! C_star : ℝ, 0 < C_star ∧ capacityMap B0 G r D C_star = C_star ∧
      ∀ q, funded q → multiEventCash B0 G q ≤ C_star := by
  obtain ⟨C, ⟨hpos, hfix, hbound⟩, huniq⟩ :=
    capacityMap_unique_fixed_point_and_upper_bound B0 G r D hB0 hD hr hG0 hG_cont hG_mono hG_conc
  refine ⟨C, ⟨hpos, hfix, fun q hq => hbound q ((hrule q).mp hq)⟩, ?_⟩
  rintro C' ⟨hpos', hfix', hbound'⟩
  exact huniq C' ⟨hpos', hfix', fun q hq => hbound' q ((hrule q).mpr hq)⟩

end Eligibility

/-! ## PublicationSeam -/

section Seam

/-- A constraint holds for a decision when its stratum is public, every read in its trace
replies as it did, and every active version is in its scope. -/
def Constraint.holdsFor (c : Constraint) (current : String → String)
    (active : List (Name .version)) : Prop :=
  s1DerivationValidForEvent c.stratum
    (c.evidence.trace.map fun e => (⟨e.1, e.2⟩ : S1ReadTraceEntry String String))
    current (fun v => v ∈ c.scope.versions) active

/-- **Version binding.** A query hypothesis, a reply that changed, or an active version outside
the scope each end a constraint's hold. -/
theorem constraint_version_binding (c : Constraint) (current : String → String)
    (active : List (Name .version)) :
    (c.stratum = .queryHyp → ¬ c.holdsFor current active) ∧
    ((∃ e ∈ c.evidence.trace, current e.1 ≠ e.2) → ¬ c.holdsFor current active) ∧
    ((∃ v ∈ active, v ∉ c.scope.versions) → ¬ c.holdsFor current active) := by
  obtain ⟨h1, h2, h3⟩ := s1_derivation_stratum_and_trace_sound c.stratum
    (c.evidence.trace.map fun e => (⟨e.1, e.2⟩ : S1ReadTraceEntry String String))
    current (fun v => v ∈ c.scope.versions) active
  refine ⟨h1, ?_, h3⟩
  rintro ⟨e, he, hne⟩
  exact h2 ⟨⟨e.1, e.2⟩, List.mem_map.mpr ⟨e, he, rfl⟩, hne⟩

end Seam

/-! ## Epistemic and AsynchronousExecution: amounts -/

/-- A bound within `[0, 1]`, as the payout interval the settlement theorems read. -/
def Interval.toPayout (i : Interval) (h0 : 0 ≤ i.lo) (hle : i.lo ≤ i.hi) (h1 : i.hi ≤ 1) :
    PayoutInterval where
  lo := (i.lo : ℝ)
  hi := (i.hi : ℝ)
  h_lo := by exact_mod_cast h0
  h_le := by exact_mod_cast hle
  h_hi := by exact_mod_cast h1

/-- The schema's bound admits an amount exactly when the payout interval holds it. -/
theorem Interval.toPayout_admits (i : Interval) (h0 : 0 ≤ i.lo) (hle : i.lo ≤ i.hi)
    (h1 : i.hi ≤ 1) (x : ℚ) :
    (Bound.within i).admits x ↔
      (i.toPayout h0 hle h1).lo ≤ (x : ℝ) ∧ (x : ℝ) ≤ (i.toPayout h0 hle h1).hi := by
  show (i.lo ≤ x ∧ x ≤ i.hi) ↔ ((i.lo : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (i.hi : ℝ))
  constructor
  · rintro ⟨a, b⟩
    exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
  · rintro ⟨a, b⟩
    exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩

/-- A bound on the quantity of an interest filled, as the fill interval of a pending order. -/
def Interval.toFill (i : Interval) (h0 : 0 ≤ i.lo) (hle : i.lo ≤ i.hi) : FillInterval where
  lo := (i.lo : ℝ)
  hi := (i.hi : ℝ)
  h_nonneg := by exact_mod_cast h0
  h_le := by exact_mod_cast hle

/-! ## FundedGrowth and EndogenousGrowth: laws -/

/-- The weights are a law over `n` cells: one for each cell, each at least zero, summing to
one. -/
def IsLawOver (n : ℕ) (p : List ℚ) : Prop := p.length = n ∧ (∀ x ∈ p, 0 ≤ x) ∧ p.sum = 1

/-- **What a law set means.** The laws it contains. A ball contains the laws whose
Kullback–Leibler divergence from its center, `klDiv center p`, is at most its radius: the form
`eprocess_implies_empirical_kl_ball` establishes around an empirical law. -/
def LawSet.contains : LawSet → List ℚ → Prop
  | .exactly weights, p => p = weights
  | .linear rows, p => ∀ row ∈ rows, (List.zipWith (fun a b => a * b) row.1 p).sum ≤ row.2
  | .ball center radius, p =>
    ∃ h : center.length = p.length,
      klDiv (fun i : Fin p.length => ((center.get (Fin.cast h.symm i) : ℚ) : ℝ))
        (fun i : Fin p.length => ((p.get i : ℚ) : ℝ)) ≤ (radius : ℝ)

/-- **What a belief over cells means.** It holds a law over its cells when one of its law sets
contains it. A belief with more law sets holds more laws: the union is kept whole. -/
def holdsLaw (cells : List Cell) (laws : List LawSet) (p : List ℚ) : Prop :=
  IsLawOver cells.length p ∧ ∃ set ∈ laws, set.contains p

/-- A belief keeps every law each of its law sets contains. -/
theorem holdsLaw_of_more (cells : List Cell) (set : LawSet) (laws : List LawSet) (p : List ℚ)
    (h : holdsLaw cells laws p) : holdsLaw cells (set :: laws) p := by
  obtain ⟨hlaw, s, hs, hp⟩ := h
  exact ⟨hlaw, s, List.mem_cons_of_mem set hs, hp⟩

end Ontology
end SemArb
