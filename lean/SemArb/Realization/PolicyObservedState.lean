import SemArb.Realization.PolicyProgram

/-! Original observations define the initial relation. A missing observation imposes
no equality, and observed values never become bounds on a continuing state. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace SemArb.Realization.PolicyObservedState

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyInvariant
open SemArb.Realization.PolicyInvariantProgram SemArb.Realization.PolicyProgram

private theorem bind_pair_spec {A B C : Type} {command : Result (A × B)}
    {next : A → B → Result C} {before : A × B → Prop} {after : C → Prop}
    (hcommand : command ⦃ before ⦄) (hnext : ∀ a b, before (a, b) → next a b ⦃ after ⦄) :
    (do let (a, b) ← command; next a b) ⦃ after ⦄ :=
  WP.spec_bind hcommand (fun ⟨a, b⟩ hab => hnext a b hab)

def ObservedAt (state : Slice Std.Usize) (observations : Slice (opt.Opt num.Q))
    (index : Nat) (env : Std.Usize → ℚ) : Prop :=
  match observations.val.getD index .None with
  | .None => True
  | .Some value => env (state.val.getD index 0#usize) = absQ value

def ObservationsHold (state : Slice Std.Usize) (observations : Slice (opt.Opt num.Q))
    (count : Nat) (env : Std.Usize → ℚ) : Prop :=
  ∀ index, index < count → ObservedAt state observations index env

theorem observations_hold_succ (state : Slice Std.Usize) (observations : Slice (opt.Opt num.Q))
    (count : Nat) (env : Std.Usize → ℚ) :
    ObservationsHold state observations (count + 1) env ↔
      ObservationsHold state observations count env ∧ ObservedAt state observations count env := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega), h count (by omega)⟩
  · rintro ⟨hbefore, hlast⟩ j hj
    by_cases heq : j = count
    · simpa only [heq] using hlast
    · exact hbefore j (by omega)

private theorem opt_q_clone_eq (value : opt.Opt num.Q) :
    opt.Opt.Insts.CoreCloneClone.clone num.Q.Insts.CoreCloneClone value = ok value := by
  cases value <;> simp [opt.Opt.Insts.CoreCloneClone.clone, q_clone_eq]

private theorem constraints_hold_one (state : List Std.Usize)
    (constraint : policy_invariant.StateConstraint) (env : Std.Usize → ℚ) :
    ConstraintsHold state [constraint] env ↔ 0 ≤ constraintValue state constraint env := by
  simp [ConstraintsHold]

def PairResult (state : Slice Std.Usize) (coordinate : Std.Usize) (value : num.Q)
    (before : alloc.vec.Vec policy_invariant.StateConstraint)
    (result : alloc.vec.Vec policy_invariant.StateConstraint × Bool) : Prop :=
  result.1.val.length ≤ before.val.length + 2 ∧
  (result.2 = true → ∀ env, ConstraintsHold state.val result.1.val env ↔
    ConstraintsHold state.val before.val env ∧ env coordinate = absQ value)

theorem append_observation_spec (dimension : Std.Usize) (state : Slice Std.Usize)
    (coordinate : Std.Usize) (value : num.Q)
    (out : alloc.vec.Vec policy_invariant.StateConstraint) (B : Nat)
    (hslen : state.val.length < Usize.max) (hv : QWF value) (hsize : qLimbs value ≤ B)
    (hout : out.val.length + 2 < Usize.max) :
    (do
      let lower ← policy_invariant.coordinate_bound dimension state coordinate value true
      let (out1, valid1) ← match lower with
        | .None => ok (out, false)
        | .Some lower => do
          let next ← policy_invariant.append_constraint out lower
          ok (next, true)
      let upper ← policy_invariant.coordinate_bound dimension state coordinate value false
      match upper with
      | .None => ok (out1, false)
      | .Some upper => do
        let next ← policy_invariant.append_constraint out1 upper
        ok (next, valid1)) ⦃ PairResult state coordinate value out ⦄ := by
  apply WP.spec_bind (coordinate_bound_spec dimension state coordinate value true B hslen hv hsize)
  intro lower hlower
  cases lower with
  | None =>
    simp only [ok_bind]
    apply WP.spec_bind (coordinate_bound_spec dimension state coordinate value false B hslen hv hsize)
    intro upper hupper
    cases upper with
    | None => simp [PairResult]
    | Some upper =>
      unfold policy_invariant.append_constraint
      apply WP.spec_bind (alloc.vec.Vec.push_spec out upper (by omega))
      intro next hnext
      simp [PairResult, hnext]
  | Some lower =>
    simp only [policy_invariant.append_constraint, Aeneas.Std.bind_assoc, ok_bind]
    change (do
      let out1 ← alloc.vec.Vec.push out lower
      let upper ← policy_invariant.coordinate_bound dimension state coordinate value false
      match upper with
      | .None => ok (out1, false)
      | .Some upper => do
        let next ← alloc.vec.Vec.push out1 upper
        ok (next, true)) ⦃ PairResult state coordinate value out ⦄
    apply WP.spec_bind (alloc.vec.Vec.push_spec out lower (by omega))
    intro out1 hout1
    apply WP.spec_bind (coordinate_bound_spec dimension state coordinate value false B hslen hv hsize)
    intro upper hupper
    cases upper with
    | None => simp [PairResult, hout1]
    | Some upper =>
      apply WP.spec_bind (alloc.vec.Vec.push_spec out1 upper (by simp [hout1]; omega))
      intro next hnext
      rw [spec_ok]
      refine ⟨by simp [hnext, hout1], ?_⟩
      intro _ env
      rw [hnext, hout1, constraints_hold_append, constraints_hold_append,
        constraints_hold_one, constraints_hold_one, hlower.2.2.2 env, hupper.2.2.2 env]
      simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro ⟨⟨hbefore, hlo⟩, hhi⟩
        exact ⟨hbefore, by linarith⟩
      · rintro ⟨hbefore, heq⟩
        exact ⟨⟨hbefore, by linarith⟩, by linarith⟩

def ObservedPrefix (state : Slice Std.Usize) (observations : Slice (opt.Opt num.Q))
    (count : Nat) (out : alloc.vec.Vec policy_invariant.StateConstraint) : Prop :=
  out.val.length ≤ 2 * count ∧
  ∀ env, ConstraintsHold state.val out.val env ↔ ObservationsHold state observations count env

theorem observed_state_loop_spec (dimension : Std.Usize) (state : Slice Std.Usize)
    (observations : Slice (opt.Opt num.Q)) (B : Nat)
    (hlen : state.val.length = observations.val.length)
    (hcapacity : 2 * state.val.length + 2 < Usize.max)
    (hvalues : ∀ value, opt.Opt.Some value ∈ observations.val → QWF value ∧ qLimbs value ≤ B) :
    policy_invariant.observed_state_constraints_loop dimension state observations
      (alloc.vec.Vec.new policy_invariant.StateConstraint) 0#usize true ⦃ result =>
      result.2 = true → ObservedPrefix state observations state.val.length result.1 ⦄ := by
  unfold policy_invariant.observed_state_constraints_loop
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec policy_invariant.StateConstraint × Std.Usize × Bool =>
      state.val.length - s.2.1.val)
    (inv := fun s : alloc.vec.Vec policy_invariant.StateConstraint × Std.Usize × Bool =>
      s.2.1.val ≤ state.val.length ∧
      (s.2.2 = true → ObservedPrefix state observations s.2.1.val s.1))
  · rintro ⟨out, i, valid⟩ ⟨hile, hprefix⟩
    dsimp only at *
    unfold policy_invariant.observed_state_constraints_loop.body
    by_cases hlt : i < Slice.len state
    · rw [ite_eq_left hlt]
      have hi : i.val < state.val.length := by simpa [Slice.len] using hlt
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        obtain ⟨hout, hmeaning⟩ := hprefix rfl
        have hio : i.val < observations.val.length := by omega
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec observations i (by simpa [Slice.length] using hio)),
          ok_bind, opt_q_clone_eq, ok_bind]
        have hstep : (do
            match observations.val[i.val]'hio with
            | .None => ok (out, true)
            | .Some value => do
              let coordinate ← Slice.index_usize state i
              let lower ← policy_invariant.coordinate_bound dimension state coordinate value true
              let (out1, valid1) ← match lower with
                | .None => ok (out, false)
                | .Some lower => do
                  let next ← policy_invariant.append_constraint out lower
                  ok (next, true)
              let upper ← policy_invariant.coordinate_bound dimension state coordinate value false
              match upper with
              | .None => ok (out1, false)
              | .Some upper => do
                let next ← policy_invariant.append_constraint out1 upper
                ok (next, valid1)) ⦃ result => result.2 = true →
                  ObservedPrefix state observations (i.val + 1) result.1 ⦄ := by
          cases hobservation : observations.val[i.val]'hio with
          | None =>
            rw [spec_ok]
            intro _
            change ObservedPrefix state observations (i.val + 1) out
            refine ⟨by omega, ?_⟩
            intro env
            rw [hmeaning, observations_hold_succ]
            have hat : ObservedAt state observations i.val env := by
              unfold ObservedAt
              rw [List.getD_eq_getElem _ _ hio, hobservation]
              trivial
            exact ⟨fun h => ⟨h, hat⟩, fun h => h.1⟩
          | Some value =>
            simp only
            rw [eq_ok_of_spec_eq (Slice.index_usize_spec state i (by simpa [Slice.length] using hi)), ok_bind]
            obtain ⟨hvwf, hvsize⟩ := hvalues value (by rw [← hobservation]; exact List.getElem_mem hio)
            apply spec_mono (append_observation_spec dimension state (state.val[i.val]'hi) value out B
              (by omega) hvwf hvsize (by omega))
            intro result hresult htrue
            refine ⟨by have := hresult.1; omega, ?_⟩
            intro env
            rw [hresult.2 htrue env, hmeaning, observations_hold_succ]
            have hat : ObservedAt state observations i.val env ↔ env (state.val[i.val]'hi) = absQ value := by
              unfold ObservedAt
              rw [List.getD_eq_getElem _ _ hio, hobservation, List.getD_eq_getElem _ _ hi]
            rw [hat]
        apply bind_pair_spec hstep
        intro next nextValid hnext
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro i1 hi1
        have hi1v : i1.val = i.val + 1 := by simpa using hi1
        rw [spec_ok]
        dsimp only
        exact ⟨⟨by omega, by simpa only [hi1v] using hnext⟩, by omega⟩
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = state.val.length := by
        have : ¬i.val < state.val.length := by simpa [Slice.len] using hlt
        omega
      simpa only [hend] using hprefix
  · refine ⟨by simp, ?_⟩
    intro _
    simp [ObservedPrefix, ConstraintsHold, ObservationsHold]

def ObservedResult (dimension : Std.Usize) (state : Slice Std.Usize)
    (observations : Slice (opt.Opt num.Q)) :
    opt.Opt (alloc.vec.Vec policy_invariant.StateConstraint) → Prop
  | .None => True
  | .Some out => state.val.length = observations.val.length ∧
      StatePrefix dimension state state.val.length ∧
      ObservedPrefix state observations state.val.length out

theorem observed_state_constraints_spec (dimension : Std.Usize) (state : Slice Std.Usize)
    (observations : Slice (opt.Opt num.Q)) (B : Nat)
    (hcapacity : 2 * state.val.length + 2 < Usize.max)
    (hvalues : ∀ value, opt.Opt.Some value ∈ observations.val → QWF value ∧ qLimbs value ≤ B) :
    policy_invariant.observed_state_constraints dimension state observations ⦃
      ObservedResult dimension state observations ⦄ := by
  unfold policy_invariant.observed_state_constraints
  by_cases hbad : Slice.len state != Slice.len observations
  · simp [hbad, ObservedResult]
  · rw [ite_eq_right hbad]
    have hlen : state.val.length = observations.val.length := by
      simpa [Slice.len] using hbad
    apply WP.spec_bind (state_indices_valid_spec dimension state (by omega))
    intro valid hvalid
    cases valid with
    | false => simp [ObservedResult]
    | true =>
      simp only [↓reduceIte]
      apply bind_pair_spec (observed_state_loop_spec dimension state observations B hlen hcapacity hvalues)
      intro out valid hresult
      cases valid with
      | false => simp [ObservedResult]
      | true =>
        simp only [↓reduceIte, spec_ok, ObservedResult]
        exact ⟨hlen, hvalid.mp rfl, hresult rfl⟩

end SemArb.Realization.PolicyObservedState
