import SemArb.Realization.Numbers

/-!
# Conditional settlement on a partially observed circuit

A completion assigns a rational to every external port and every wire, respecting the
known observations and each step's ordinary `World.ScalarExpr` equation. We show that
each value computed by the extracted evaluator agrees with **every** such completion.
In particular, an absent observation in an unchosen arm needs no guessed value. Bounds
on limb counts are local to the actual operands; they are not a cutoff on graph size.
This is arithmetic on an already bound graph, not a proof of publisher applicability.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace SemArb.Realization.Circuit
open Aeneas Aeneas.Std Aeneas.Std.WP Result exact SemArb.Realization.Numbers

abbrev Cell := opt.Opt num.Q
abbrev Step := amount.ScalarExpr Std.Usize

/-- An observation that has not been made places no restriction on its completions. -/
def Agrees (x : ℚ) (b : Nat) : Cell → Prop
  | .None => True
  | .Some q => absQ q = x ∧ QWF q ∧ qLimbs q ≤ b

def Frame (xs : List Cell) (ρ : Nat → ℚ) (width : Nat → Nat) : Prop :=
  ∀ i (hi : i < xs.length), Agrees (ρ i) (width i) xs[i]

def Wire (n : Nat) (width : Nat → Nat) (b : Nat) (e : Step) : Prop :=
  ∃ i : Std.Usize, e = .Input i ∧ i.val < n ∧ width i.val ≤ b

/-- Widths of the direct operands, *including* unchosen arms. -/
def Operands (n : Nat) (width : Nat → Nat) (b : Nat) : Step → Prop
  | .Const q => qLimbs q ≤ b
  | .Input i => i.val < n ∧ width i.val ≤ b
  | .Neg a => Wire n width b a
  | .Round _ qm a => Wire n width b a ∧ posQLimbs qm ≤ b
  | .Add a c | .Mul a c | .Least a c | .Greatest a c => Wire n width b a ∧ Wire n width b c
  | .DivOr a c z => Wire n width b a ∧ Wire n width b c ∧ Wire n width b z
  | .IfLe a c y z => Wire n width b a ∧ Wire n width b c ∧ Wire n width b y ∧ Wire n width b z

/-- Selection and comparison do not grow the selected rational. -/
def resultBound (b : Nat) : Step → Nat
  | .Add _ _ | .Mul _ _ | .DivOr _ _ _ => 2 * b + 1
  | .Round _ qm _ => b + 2 * posQLimbs qm + 2
  | .Input _ | .Const _ | .Neg _ | .Least _ _ | .Greatest _ _ | .IfLe _ _ _ _ => b

private theorem clone_cell (x : Cell) :
    opt.Opt.Insts.CoreCloneClone.clone num.Q.Insts.CoreCloneClone x = ok x := by
  cases x with
  | None => rfl
  | Some q =>
    unfold opt.Opt.Insts.CoreCloneClone.clone
    change (do let z ← num.Q.Insts.CoreCloneClone.clone q; ok (opt.Opt.Some z)) = _
    simp [q_clone_eq]

private theorem read_spec (xs : Slice Cell) (ρ : Nat → ℚ) (width : Nat → Nat)
    (hf : Frame xs.val ρ width) (b : Nat) (e : Step) (he : ScalarExprWF e)
    (hw : Wire xs.val.length width b e) :
    circuit.read xs e ⦃ r => Agrees ((absScalarExpr (fun i => i.val) e he).eval ρ) b r ⦄ := by
  obtain ⟨i, rfl, hi, hb⟩ := hw
  simp only [circuit.read]
  rw [eq_ok_of_spec_eq (Slice.index_usize_spec xs i (by simpa [Slice.length] using hi))]
  simp only [ok_bind, clone_cell, spec_ok, absScalarExpr, World.ScalarExpr.eval]
  have h := hf i.val hi
  generalize xs.val[i.val] = r at h ⊢
  cases r <;> simp only [Agrees] at h ⊢
  grind

private theorem binary_spec (xs : Slice Cell) (ρ : Nat → ℚ) (width : Nat → Nat)
    (hf : Frame xs.val ρ width) (b : Nat) (hcap : 6 * b + 10 < Usize.max)
    (op : amount.LegCombine) (a c : Step) (ha : ScalarExprWF a) (hc : ScalarExprWF c)
    (hwa : Wire xs.val.length width b a) (hwc : Wire xs.val.length width b c) :
    circuit.combine xs op a c ⦃ r =>
      Agrees ((absLegCombine op).step ((absScalarExpr (fun i => i.val) a ha).eval ρ)
        ((absScalarExpr (fun i => i.val) c hc).eval ρ))
        (match op with | .Sum | .Product => 2 * b + 1 | .Least | .Greatest => b) r ⦄ := by
  unfold circuit.combine
  apply WP.spec_bind (read_spec xs ρ width hf b a ha hwa)
  intro x hx
  cases x with
  | None => simp only [spec_ok, Agrees]
  | Some x =>
    obtain ⟨hx, hfx, hbx⟩ := hx
    apply WP.spec_bind (read_spec xs ρ width hf b c hc hwc)
    intro y hy
    cases y with
    | None => simp only [spec_ok, Agrees]
    | Some y =>
      obtain ⟨hy, hfy, hby⟩ := hy
      cases op <;> simp only [amount.LegCombine.step, absLegCombine, World.LegCombine.step]
      · apply WP.spec_bind (q_add_spec x y hfx hfy (by omega))
        rintro z ⟨hv, hw, hl⟩; rw [spec_ok]; exact ⟨by rw [hv,hx,hy], hw, by omega⟩
      · apply WP.spec_bind (q_mul_spec x y hfx hfy (by omega))
        rintro z ⟨hv, hw, hl⟩; rw [spec_ok]; exact ⟨by rw [hv,hx,hy], hw, by omega⟩
      · apply WP.spec_bind (q_min_spec x y hfx hfy (by omega))
        rintro z ⟨hv, hw, hl⟩; rw [spec_ok]; exact ⟨by rw [hv,hx,hy], hw, by omega⟩
      · apply WP.spec_bind (q_max_spec x y hfx hfy (by omega))
        rintro z ⟨hv, hw, hl⟩; rw [spec_ok]; exact ⟨by rw [hv,hx,hy], hw, by omega⟩

/-- A known intermediate value is the same for every completion of the observations. -/
theorem evaluate_step_spec (xs : Slice Cell) (ρ : Nat → ℚ) (width : Nat → Nat)
    (hf : Frame xs.val ρ width) (b : Nat) (hcap : 6 * b + 10 < Usize.max)
    (e : Step) (he : ScalarExprWF e) (hw : Operands xs.val.length width b e) :
    circuit.evaluate_step xs e ⦃ r =>
      Agrees ((absScalarExpr (fun i => i.val) e he).eval ρ) (resultBound b e) r ⦄ := by
  cases e with
  | Const q =>
    simp only [circuit.evaluate_step, q_clone_eq, ok_bind, spec_ok]
    exact ⟨rfl, he, hw⟩
  | Input i =>
    exact read_spec xs ρ width hf b (.Input i) he ⟨i, rfl, hw⟩
  | Add a c => exact binary_spec xs ρ width hf b hcap .Sum a c he.1 he.2 hw.1 hw.2
  | Mul a c => exact binary_spec xs ρ width hf b hcap .Product a c he.1 he.2 hw.1 hw.2
  | Least a c => exact binary_spec xs ρ width hf b hcap .Least a c he.1 he.2 hw.1 hw.2
  | Greatest a c => exact binary_spec xs ρ width hf b hcap .Greatest a c he.1 he.2 hw.1 hw.2
  | Neg a =>
    unfold circuit.evaluate_step
    apply WP.spec_bind (read_spec xs ρ width hf b a he hw)
    intro x hx
    cases x with
    | None => simp only [spec_ok, Agrees]
    | Some x =>
      obtain ⟨hx, hfx, hbx⟩ := hx
      apply WP.spec_bind (q_neg_spec x hfx)
      rintro z ⟨hv, hwf, hl⟩; rw [spec_ok]; exact ⟨by rw [hv,hx]; rfl, hwf, hl.le.trans hbx⟩
  | Round mode qm a =>
    unfold circuit.evaluate_step
    apply WP.spec_bind (read_spec xs ρ width hf b a he.2 hw.1)
    intro x hx
    cases x with
    | None => simp only [spec_ok, Agrees]
    | Some x =>
      obtain ⟨hx, hfx, hbx⟩ := hx
      have hqm := hw.2
      apply WP.spec_bind (rounding_apply_spec mode qm x he.1 hfx (by omega))
      rintro z ⟨hv, hwf, hl⟩; rw [spec_ok]
      exact ⟨by rw [hv,hx]; rfl, hwf, by simp only [resultBound]; omega⟩
  | DivOr a c z =>
    unfold circuit.evaluate_step
    apply WP.spec_bind (read_spec xs ρ width hf b c he.2.1 hw.2.1)
    intro y hy
    cases y with
    | None => simp only [spec_ok, Agrees]
    | Some y =>
      obtain ⟨hy, hfy, hby⟩ := hy
      simp only [absScalarExpr, World.ScalarExpr.eval, ← hy, resultBound]
      cases y with
      | Zero =>
        simp only [absQ, ↓reduceIte]
        apply spec_mono (read_spec xs ρ width hf b z he.2.2 hw.2.2)
        intro r hr
        cases r with
        | None => trivial
        | Some _ => exact ⟨hr.1,hr.2.1,by have := hr.2.2; omega⟩
      | Of sign size =>
        have hn : absQ (.Of sign size) ≠ 0 := by
          have hp := absPosQ_pos size hfy
          cases sign <;> simp [absQ, absSignQ] <;> linarith
        rw [ite_eq_right hn]
        apply WP.spec_bind (read_spec xs ρ width hf b a he.1 hw.1)
        intro x hx
        cases x with
        | None => simp only [spec_ok, Agrees]
        | Some x =>
          obtain ⟨hx, hfx, hbx⟩ := hx
          simp only [qLimbs] at hby
          apply WP.spec_bind (q_over_spec x sign size hfx hfy (by omega))
          rintro r ⟨hv, hwf, hl⟩; rw [spec_ok]
          exact ⟨by rw [hv,hx]; rfl, hwf, by omega⟩
  | IfLe a c y z =>
    unfold circuit.evaluate_step
    apply WP.spec_bind (read_spec xs ρ width hf b a he.1 hw.1)
    intro x hx
    cases x with
    | None => simp only [spec_ok, Agrees]
    | Some x =>
      obtain ⟨hx, hfx, hbx⟩ := hx
      apply WP.spec_bind (read_spec xs ρ width hf b c he.2.1 hw.2.1)
      intro v hv
      cases v with
      | None => simp only [spec_ok, Agrees]
      | Some v =>
        obtain ⟨hv, hfv, hbv⟩ := hv
        apply WP.spec_bind (q_compare_spec x v hfx hfv (by omega))
        intro cmp hcmp
        simp only [absScalarExpr, World.ScalarExpr.eval, ← hx, ← hv, resultBound]
        cases cmp with
        | Less =>
          rw [ite_eq_left (le_of_lt hcmp)]
          exact read_spec xs ρ width hf b y he.2.2.1 hw.2.2.1
        | Equal =>
          rw [ite_eq_left (le_of_eq hcmp)]
          exact read_spec xs ρ width hf b y he.2.2.1 hw.2.2.1
        | Greater =>
          rw [ite_eq_right (not_le.mpr hcmp)]
          exact read_spec xs ρ width hf b z he.2.2.2 hw.2.2.2

private theorem frame_push {xs : List Cell} {ρ : Nat → ℚ} {width : Nat → Nat} {r : Cell}
    (hf : Frame xs ρ width) (hr : Agrees (ρ xs.length) (width xs.length) r) :
    Frame (xs ++ [r]) ρ width := by
  intro i hi
  by_cases h : i < xs.length
  · rw [List.getElem_append_left h]; exact hf i h
  · have hi' : i = xs.length := by simp only [List.length_append, List.length_singleton] at hi; omega
    subst i
    simpa using hr

/-- Machine capacity for each instruction and its own direct operands; no bound on the
number of times a prior value may be reused. The last equation defines a total completion. -/
def Completion (n : Nat) (steps : List Step) (ρ : Nat → ℚ) (width : Nat → Nat) : Prop :=
  ∀ i (hi : i < steps.length), ∃ (b : Nat) (he : ScalarExprWF steps[i]),
    6 * b + 10 < Usize.max ∧ Operands (n + i) width b steps[i] ∧
    resultBound b steps[i] ≤ width (n + i) ∧
    ρ (n + i) = (absScalarExpr (fun j => j.val) steps[i] he).eval ρ

/-- An arbitrary-length execution extends the original observations by one slot per
instruction, preserving agreement with every total completion, including shared subgraphs. -/
theorem evaluate_spec (initial : alloc.vec.Vec Cell) (steps : Slice Step)
    (ρ : Nat → ℚ) (width : Nat → Nat) (hf : Frame initial.val ρ width)
    (hsize : initial.val.length + steps.val.length < Usize.max)
    (hc : Completion initial.val.length steps.val ρ width) :
    circuit.evaluate initial steps ⦃ out =>
      out.val.length = initial.val.length + steps.val.length ∧ Frame out.val ρ width ⦄ := by
  unfold circuit.evaluate circuit.evaluate_loop
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec Cell × Std.Usize => steps.val.length - st.2.val)
    (inv := fun st : alloc.vec.Vec Cell × Std.Usize =>
      st.2.val ≤ steps.val.length ∧ st.1.val.length = initial.val.length + st.2.val ∧
      Frame st.1.val ρ width)
  · rintro ⟨frame, i⟩ ⟨hi, hlen, hframe⟩
    dsimp only at *
    unfold circuit.evaluate_loop.body
    by_cases h : i < Slice.len steps
    · rw [ite_eq_left h]
      have hi' : i.val < steps.val.length := by simpa [Slice.len] using h
      obtain ⟨b, he, hcap, hw, hbound, heq⟩ := hc i.val hi'
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec steps i (by simpa [Slice.length] using hi'))]
      simp only [ok_bind]
      apply WP.spec_bind (evaluate_step_spec (alloc.vec.Vec.deref frame) ρ width (by simpa [alloc.vec.Vec.deref] using hframe) b hcap
        steps.val[i.val] he (by simpa [alloc.vec.Vec.deref, hlen] using hw))
      intro r hr
      have hpush : Frame (frame.val ++ [r]) ρ width := by
        apply frame_push hframe
        rw [hlen, heq]
        cases r with
        | None => trivial
        | Some _ => exact ⟨hr.1, hr.2.1, hr.2.2.trans hbound⟩
      apply WP.spec_bind (alloc.vec.Vec.push_spec frame r (by omega))
      intro next hnext
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
      intro j hj
      have hj' : j.val = i.val + 1 := by simpa using hj
      simp only [spec_ok]
      exact ⟨⟨by omega, by simp [hnext, hlen, hj', Nat.add_assoc], by rwa [hnext]⟩, by omega⟩
    · rw [ite_eq_right h, spec_ok]
      have hn : ¬ i.val < steps.val.length := by simpa [Slice.len] using h
      exact ⟨by omega, hframe⟩
  · simpa using hf

/-- A flag is binary even when an intermediate scalar need not be a fraction. -/
def Domain (sort : circuit.Sort) (x : ℚ) : Prop :=
  match sort with
  | .Flag => x = 0 ∨ x = 1
  | .Scalar => 0 ≤ x ∧ x ≤ 1

theorem in_domain_spec (x : num.Q) (sort : circuit.Sort) (hw : QWF x)
    (hc : qLimbs x + 1 < Usize.max) :
    circuit.in_domain x sort ⦃ b => b = true ↔ Domain sort (absQ x) ⦄ := by
  unfold circuit.in_domain
  apply WP.spec_bind q_one_spec
  rintro one ⟨h1, hw1, hb1⟩
  apply WP.spec_bind (q_compare_spec x one hw hw1 (by omega))
  intro c hcmp
  rw [h1] at hcmp
  cases c with
  | Equal =>
    simp only [cmpRel] at hcmp
    cases sort <;> simp [Domain, hcmp]
  | Greater =>
    simp only [cmpRel] at hcmp
    cases sort <;> simp [Domain] <;> grind
  | Less =>
    simp only [cmpRel] at hcmp
    cases sort with
    | Flag =>
      apply spec_mono (q_is_zero_spec x hw)
      intro b hb
      simp only [Domain]; grind
    | Scalar =>
      apply WP.spec_bind (q_is_negative_spec x hw)
      intro b hb
      simp only [spec_ok, Domain]; grind

def InBounds (n : Nat) (out : circuit.Output) : Prop :=
  out.slot.val < n ∧ ∀ i, out.guard = .Some i → i.val < n

def Active (ρ : Nat → ℚ) (out : circuit.Output) : Prop :=
  match out.guard with
  | .None => True
  | .Some i => ρ i.val ≠ 0

def Award (ρ : Nat → ℚ) (out : circuit.Output) : Cell → Prop
  | .None => ¬ Active ρ out
  | .Some q => Active ρ out ∧ absQ q = ρ out.slot.val ∧ Domain out.sort (absQ q) ∧ QWF q

def IfEstablished {α : Type} (P : α → Prop) : certificate.Verdict α → Prop
  | .Established r => P r
  | .Rejected _ | .Refuted _ _ _ => True

/-- Missing active values reject. An absent *successful* output can only be an inactive
clause, and a present one has the same bounded amount in every compatible completion. -/
theorem project_spec (xs : Slice Cell) (ρ : Nat → ℚ) (width : Nat → Nat)
    (hf : Frame xs.val ρ width) (out : circuit.Output) (hb : InBounds xs.val.length out)
    (hc : width out.slot.val + 1 < Usize.max) :
    circuit.project xs out ⦃ r => IfEstablished (Award ρ out) r ⦄ := by
  have hslot := eq_ok_of_spec_eq (Slice.index_usize_spec xs out.slot
    (by simpa [Slice.length] using hb.1))
  have hvalue := hf out.slot.val hb.1
  have hpay (ha : Active ρ out) :
      circuit.project xs {out with guard := .None} ⦃ r => IfEstablished (Award ρ out) r ⦄ := by
    simp only [circuit.project, hslot, ok_bind]
    generalize xs.val[out.slot.val]'hb.1 = cell at hvalue ⊢
    cases cell with
    | None => simp [IfEstablished]
    | Some q =>
      obtain ⟨hv, hw, hl⟩ := hvalue
      apply WP.spec_bind (in_domain_spec q out.sort hw (by omega))
      intro b hdom
      cases b with
      | false => simp [IfEstablished]
      | true => simp [q_clone_eq, IfEstablished, Award, ha, ← hv, hw, hdom.mp rfl]
  cases hguard : out.guard with
  | None =>
    have h := hpay (by simp [Active, hguard])
    simpa only [circuit.project, hguard] using h
  | Some i =>
    have hi := hb.2 i hguard
    have hg := hf i.val hi
    simp only [circuit.project, hguard,
      eq_ok_of_spec_eq (Slice.index_usize_spec xs i (by simpa [Slice.length] using hi)), ok_bind]
    generalize xs.val[i.val] = cell at hg ⊢
    cases cell with
    | None => simp [IfEstablished]
    | Some q =>
      apply WP.spec_bind (q_is_zero_spec q hg.2.1)
      intro b hz
      rw [hg.1] at hz
      cases b with
      | true => simp [IfEstablished, Award, Active, hguard, hz.mp rfl]
      | false =>
        have ha : Active ρ out := by simp [Active, hguard, ← hz]
        simpa only [circuit.project, Bool.false_eq_true, ↓reduceIte] using hpay ha

private theorem project_all_spec (xs : Slice Cell) (outputs : Slice circuit.Output)
    (ρ : Nat → ℚ) (width : Nat → Nat) (hf : Frame xs.val ρ width)
    (hsize : outputs.val.length < Usize.max)
    (hb : ∀ o ∈ outputs.val, InBounds xs.val.length o ∧ width o.slot.val + 1 < Usize.max) :
    circuit.project_all xs outputs ⦃ r =>
      IfEstablished (fun v => List.Forall₂ (Award ρ) outputs.val v.val) r ⦄ := by
  unfold circuit.project_all circuit.project_all_loop
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec Cell × Std.Usize => outputs.val.length - st.2.val)
    (inv := fun st : alloc.vec.Vec Cell × Std.Usize =>
      st.2.val ≤ outputs.val.length ∧ st.1.val.length = st.2.val ∧
      List.Forall₂ (Award ρ) (outputs.val.take st.2.val) st.1.val)
  · rintro ⟨vs, i⟩ ⟨hi, hlen, hprior⟩
    dsimp only at *
    unfold circuit.project_all_loop.body
    by_cases h : i < Slice.len outputs
    · rw [ite_eq_left h]
      have hit : i.val < outputs.val.length := by simpa [Slice.len] using h
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec outputs i (by simpa [Slice.length] using hit))]
      simp only [ok_bind]
      have ho := hb _ (List.getElem_mem hit)
      apply WP.spec_bind (project_spec xs ρ width hf outputs.val[i.val] ho.1 ho.2)
      intro v hv
      cases v with
      | Rejected _ | Refuted _ _ _ => simp [IfEstablished]
      | Established cell =>
        apply WP.spec_bind (alloc.vec.Vec.push_spec vs cell (by omega))
        intro next hnext
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro j hj
        have hj' : j.val = i.val + 1 := by simpa using hj
        simp only [spec_ok]
        refine ⟨⟨by omega, by simp [hnext, hlen, hj'], ?_⟩, by omega⟩
        rw [hnext, hj', List.take_succ_eq_append_getElem hit]
        exact List.rel_append hprior (.cons hv .nil)
    · rw [ite_eq_right h, spec_ok]
      have hn : ¬ i.val < outputs.val.length := by simpa [Slice.len] using h
      rw [show i.val = outputs.val.length by omega, List.take_length] at hprior
      exact hprior
  · simp [alloc.vec.Vec.new]

private theorem bind_spec (inputs : Slice Cell) (sorts : Slice circuit.Sort)
    (ρ : Nat → ℚ) (width : Nat → Nat) (hf : Frame inputs.val ρ width)
    (hlen : inputs.val.length ≤ sorts.val.length) (hsize : inputs.val.length < Usize.max)
    (hcap : ∀ i, i < inputs.val.length → width i + 1 < Usize.max) :
    circuit.bind inputs sorts ⦃ r => ∀ f, r = .Some f → f.val = inputs.val ⦄ := by
  unfold circuit.bind circuit.bind_loop
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec Cell × Std.Usize => inputs.val.length - st.2.val)
    (inv := fun st : alloc.vec.Vec Cell × Std.Usize =>
      st.2.val ≤ inputs.val.length ∧ st.1.val = inputs.val.take st.2.val)
  · rintro ⟨vs,i⟩ ⟨hi,hvs⟩
    dsimp only at *
    unfold circuit.bind_loop.body
    by_cases h : i < Slice.len inputs
    · rw [ite_eq_left h]
      have hit : i.val < inputs.val.length := by simpa [Slice.len] using h
      have hsort : i.val < sorts.val.length := by omega
      have hv := hf i.val hit
      have hvl : vs.val.length = i.val := by simp [hvs, List.length_take_of_le hi]
      have hsnoc := List.take_succ_eq_append_getElem hit
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec inputs i (by simpa [Slice.length] using hit))]
      simp only [ok_bind]
      generalize inputs.val[i.val] = cell at hv hsnoc ⊢
      cases cell with
      | None =>
        rw [clone_cell]; simp only [ok_bind]
        apply WP.spec_bind (alloc.vec.Vec.push_spec vs .None (by omega))
        intro next hnext
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro j hj
        have hj' : j.val = i.val + 1 := by simpa using hj
        simp only [spec_ok]; exact ⟨⟨by omega, by rw [hj', hnext, hvs, hsnoc]⟩, by omega⟩
      | Some q =>
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec sorts i (by simpa [Slice.length] using hsort))]
        simp only [ok_bind]
        apply WP.spec_bind (in_domain_spec q sorts.val[i.val] hv.2.1
          (by have := hv.2.2; have := hcap i.val hit; omega))
        intro b _
        cases b with
        | false => simp
        | true =>
          simp only [↓reduceIte, clone_cell, ok_bind]
          apply WP.spec_bind (alloc.vec.Vec.push_spec vs (.Some q) (by omega))
          intro next hnext
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro j hj
          have hj' : j.val = i.val + 1 := by simpa using hj
          simp only [spec_ok]; exact ⟨⟨by omega, by rw [hj', hnext, hvs, hsnoc]⟩, by omega⟩
    · rw [ite_eq_right h, spec_ok]
      have hn : ¬ i.val < inputs.val.length := by simpa [Slice.len] using h
      rw [show i.val = inputs.val.length by omega, List.take_length] at hvs
      simpa using hvs
  · simp [alloc.vec.Vec.new]

/-- For a validated graph and compatible completion, every successful checked result
preserves output order, branch activity, units of normalized cash and exact value. No
assumption that the required input observations are present or that evaluation succeeds. -/
theorem check_spec (inputs : Slice Cell) (units : Slice unit.UnitSpec) (sorts : Slice circuit.Sort)
    (steps : Slice Step) (outputs : Slice circuit.Output) (ρ : Nat → ℚ) (width : Nat → Nat)
    (hvalid : circuit.validate units sorts steps outputs = ok (.Established ()))
    (hlen : inputs.val.length ≤ sorts.val.length)
    (hsize : inputs.val.length + steps.val.length < Usize.max)
    (hout : outputs.val.length < Usize.max)
    (hcap : ∀ i, i < inputs.val.length → width i + 1 < Usize.max)
    (hf : Frame inputs.val ρ width) (hc : Completion inputs.val.length steps.val ρ width)
    (hb : ∀ o ∈ outputs.val, InBounds (inputs.val.length + steps.val.length) o ∧
      width o.slot.val + 1 < Usize.max) :
    circuit.check inputs units sorts steps outputs ⦃ r =>
      IfEstablished (fun v => List.Forall₂ (Award ρ) outputs.val v.val) r ⦄ := by
  simp only [circuit.check]
  split
  · simp [IfEstablished]
  · simp only [hvalid, ok_bind]
    apply WP.spec_bind (bind_spec inputs sorts ρ width hf hlen (by omega) hcap)
    intro v hv
    cases v with
    | None => simp [IfEstablished]
    | Some initial =>
      have heq := hv initial rfl
      apply WP.spec_bind (evaluate_spec initial steps ρ width (by rwa [heq])
        (by rwa [heq]) (by rwa [heq]))
      rintro frame ⟨hl, hframe⟩
      apply project_all_spec (alloc.vec.Vec.deref frame) outputs ρ width
        (by simpa [alloc.vec.Vec.deref] using hframe) hout
      simpa [alloc.vec.Vec.deref, hl, heq] using hb

end SemArb.Realization.Circuit
