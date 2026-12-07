import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import S1.Relations
import S1.EffectMECE

/-!
# World Exactness, Conservativity, Non-Disturbance, and Positive vs. Negative Framing

Formalizes the world-side axioms of a well-posed System One judgment `(W, φ, M)`:
1. Conservativity: a judgment framing preserves the exact model set `Mod(W)`; leading
   assumptions and false narrowings strictly shrink `Mod(W)` and collapse to `∅` on clash.
2. Locality / `σ(W)`-measurability: a predicate is well-posed on `W` iff it factors through
   the local world restriction `res_W`; ambiguous free-parameter predicates ("is it tall?")
   and out-of-scope predicates ("tallest in the world" on a Manhattan-only world) fail measurability.
3. Positive resolution extension-invariance vs. negative-complement non-locality: a positive
   resolution of the identity on `W` stays valid and invariant under *every* extension `W ↪ W'`
   of the universe, whereas a negative external exclusion ("NOT in Manhattan") breaks and
   collapses to `∅` under compatible world extensions.
4. Non-disturbance: non-disturbing readout channels commute identically; disturbing prompt
   framings alter readout probabilities and break commutativity.
-/

namespace S1
open Finset

/-! ## 1. Conservativity vs. Leading / False-Premise Narrowing -/

section Conservativity

variable {Ω Y : Type*}

/-- Framing `C_τ` is conservative on world `ModW` iff every admissible world satisfies `C_τ`. -/
def IsConservative (ModW Cτ : Set Ω) : Prop := ModW ⊆ Cτ

/-- A conservative framing leaves the framed model set and collecting answer image identically unchanged. -/
theorem conservative_preserves_answers (ModW Cτ : Set Ω) (q : Ω → Y)
    (hcons : IsConservative ModW Cτ) :
    ModW ∩ Cτ = ModW ∧ q '' (ModW ∩ Cτ) = q '' ModW := by
  have heq : ModW ∩ Cτ = ModW := Set.inter_eq_left.mpr hcons
  exact ⟨heq, by rw [heq]⟩

/-- Any non-conservative (leading / assuming / false-narrowing) framing strictly shrinks `ModW`,
and collapses to `∅` whenever it conflicts with `ModW`. -/
theorem nonConservative_shrinks_or_empties (ModW Cτ : Set Ω) (q : Ω → Y)
    (hnc : ¬ IsConservative ModW Cτ) :
    (ModW ∩ Cτ ⊂ ModW) ∧ (Disjoint ModW Cτ → q '' (ModW ∩ Cτ) = ∅) := by
  refine ⟨⟨Set.inter_subset_left, fun hsub => hnc (fun ω hω => (hsub hω).2)⟩, ?_⟩
  intro hdisj
  rw [Set.disjoint_iff_inter_eq_empty.mp hdisj, Set.image_empty]

end Conservativity

/-! ## 2. Local Support (`σ(W)`-Measurability) & Ungrounded / Out-of-Scope Predicates -/

section LocalityAndMeasurability

variable {Ω ΩW Y : Type*}

/-- A predicate `φ : Ω → Y` is locally grounded on `W` (measurable w.r.t. `resW : Ω → ΩW`)
iff worlds with identical restriction to `W` yield identical answers. -/
def LocallyGrounded (resW : Ω → ΩW) (φ : Ω → Y) : Prop :=
  ∀ ω₁ ω₂, resW ω₁ = resW ω₂ → φ ω₁ = φ ω₂

/-- Exact factorization criterion: `φ` is locally grounded on `W` iff it factors through `resW`. -/
theorem locallyGrounded_iff_factors (resW : Ω → ΩW) (hsurj : Function.Surjective resW)
    (φ : Ω → Y) :
    LocallyGrounded resW φ ↔ ∃ φW : ΩW → Y, ∀ ω, φ ω = φW (resW ω) := by
  classical
  constructor
  · intro hloc
    refine ⟨fun w => φ (Classical.choose (hsurj w)), fun ω => ?_⟩
    exact hloc ω _ (Classical.choose_spec (hsurj (resW ω))).symm
  · rintro ⟨φW, hfac⟩ ω₁ ω₂ hEq
    rw [hfac ω₁, hfac ω₂, hEq]

/-- Concrete witness of both world-judgment disproportionalities on a local height list `W`:
1. Ambiguous predicate ("is building 0 tall?" with free ungrounded threshold `θ ∉ W`),
2. Out-of-scope predicate ("is building 0 tallest in the world?" depending on an external height `h_ext ∉ W`).
Both fail `LocallyGrounded resW`. -/
theorem ungroundedAndOutOfScopeFailMeasurability :
    -- Local world `W` fixes a Manhattan height `h_local = 500`; ambient state adds `(θ, h_ext)`
    let resW : ℕ × ℕ × ℕ → ℕ := fun s => s.1
    let isTall : ℕ × ℕ × ℕ → Bool := fun (h_loc, θ, _) => decide (θ ≤ h_loc)
    let isWorldTallest : ℕ × ℕ × ℕ → Bool := fun (h_loc, _, h_ext) => decide (h_ext ≤ h_loc)
    ¬ LocallyGrounded resW isTall ∧ ¬ LocallyGrounded resW isWorldTallest := by
  constructor
  · intro h
    have hEq := h (500, 400, 0) (500, 600, 0) rfl
    exact Bool.noConfusion hEq
  · intro h
    have hEq := h (500, 0, 400) (500, 0, 828) rfl
    exact Bool.noConfusion hEq

end LocalityAndMeasurability

/-! ## 3. Positive Resolution Extension-Invariance vs. Negative-Complement Non-Locality -/

section PositiveVsNegative

/-- Pulling back a positive effect resolution `E` on local world `ΩW` along *any* world extension
`proj : ΩExt → ΩW` preserves positivity, resolution of the identity, and complete invariance
to every external coordinate outside `W` — with zero mention of the external complement. -/
theorem positiveResolutionExtensionInvariant {M ΩW ΩExt : Type*} [Fintype M]
    (E : EffectResolution M ΩW) (proj : ΩExt → ΩW) :
    let Eext : EffectResolution M ΩExt :=
      { effect := fun m ω => E.effect m (proj ω)
        nonneg := fun m ω => E.nonneg m (proj ω)
        sum_one := fun ω => E.sum_one (proj ω) }
    ∀ ω₁ ω₂ : ΩExt, proj ω₁ = proj ω₂ → ∀ m, Eext.effect m ω₁ = Eext.effect m ω₂ := by
  intro Eext ω₁ ω₂ hEq m
  simp only [Eext, hEq]

/-- Any negative external exclusion `¬P` (e.g., "the tallest building in the world is NOT in
Manhattan") breaks under a compatible extension of the local world `W` in which `P` holds,
collapsing the framed model set to `∅` even though `W` itself was completely consistent. -/
theorem negativeOvercorrectionBreaksExtension {ΩW ΩExt : Type*}
    (proj : ΩExt → ΩW) (w₀ : ΩW) (P : ΩExt → Prop)
    (hext_P : ∃ ω : ΩExt, proj ω = w₀ ∧ P ω) :
    let ModW : Set ΩExt := {ω | proj ω = w₀}
    let NegPatch : Set ΩExt := {ω | ¬ P ω}
    ModW.Nonempty ∧ ¬ IsConservative ModW NegPatch ∧
    -- If the extended world additionally establishes P, the negative patch collapses Mod to ∅
    ({ω | proj ω = w₀ ∧ P ω} ∩ NegPatch = ∅) := by
  obtain ⟨ω, hproj, hP⟩ := hext_P
  refine ⟨⟨ω, hproj⟩, ?_, ?_⟩
  · intro hcons
    exact hcons hproj hP
  · ext x
    simp

end PositiveVsNegative

/-! ## 4. Non-Disturbance & Non-Commuting Prompt Instruments -/

section NonDisturbance

variable {Ω M : Type} [Fintype Ω] [Fintype M]

/-- Expected effect distribution obtained by pairing a state distribution `ρ` on `Ω`
with a positive effect resolution `E`. -/
def readoutEffect (E : EffectResolution M Ω) (ρ : Ω → ℝ) (m : M) : ℝ :=
  ∑ ω, ρ ω * E.effect m ω

/-- Action of a Markov instrument channel `I : Ω → Ω → ℝ` on a world state distribution `ρ`. -/
def applyInstrument (I : Ω → Ω → ℝ) (ρ : Ω → ℝ) (ω' : Ω) : ℝ :=
  ∑ ω, ρ ω * I ω ω'

/-- Identity (non-disturbing) instrument channel. -/
def idInstrument [DecidableEq Ω] : Ω → Ω → ℝ := fun ω ω' => if ω = ω' then 1 else 0

theorem nonDisturbing_preserves_readout [DecidableEq Ω]
    (E : EffectResolution M Ω) (ρ : Ω → ℝ) (m : M) :
    readoutEffect E (applyInstrument idInstrument ρ) m = readoutEffect E ρ m := by
  have hρ : applyInstrument idInstrument ρ = ρ := by
    funext ω'
    simp [applyInstrument, idInstrument]
  rw [hρ]

/-- Counterexample: two disturbing prompt framing channels `I₁, I₂` on a 2-state latent space
fail to commute (`I₁ ∘ I₂ ≠ I₂ ∘ I₁`) and strictly shift the readout effect distribution. -/
theorem disturbingInstrumentsFailToCommute :
    let I₁ : Bool → Bool → ℝ := fun _ ω' => if ω' then 1 else 0      -- pins state to true
    let I₂ : Bool → Bool → ℝ := fun ω ω' => if ω != ω' then 1 else 0 -- flips state
    let ρ₀ : Bool → ℝ := fun ω => if ω then 1 / 2 else 1 / 2
    applyInstrument I₁ (applyInstrument I₂ ρ₀) true ≠
      applyInstrument I₂ (applyInstrument I₁ ρ₀) true := by
  simp [applyInstrument, Fintype.sum_bool]

end NonDisturbance

end S1
