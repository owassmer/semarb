import SemArb.Realization.NumbersQ
import SemArb.World.LinearCertificates

/-!
Incremental optimality on one fixed matrix. Rows price the dual point, and
columns price the primal point. The touched set includes every changed
coordinate and every opposite coordinate incident to a changed point. The
witness may be arbitrarily bad; it supplies no basis optimality premise.
-/
set_option autoImplicit false

namespace SemArb.Realization.SparseIncremental
open SemArb.World.LinearCertificates
open SemArb.Realization.Numbers
open Aeneas Aeneas.Std Aeneas.Std.WP Result exact

/-- The extracted objective change is the difference of the products, not
    the differential of the dot product at the old point. -/
theorem revalue_spec (t x p x' p' : num.Q)
    (ht : QWF t) (hx : QWF x) (hp : QWF p) (hx' : QWF x') (hp' : QWF p')
    (hcap : 2 * (qLimbs t + qLimbs x + qLimbs p + qLimbs x' + qLimbs p' + 1) + 4 < Usize.max) :
    sparse.incremental.revalue t x p x' p' ⦃ r =>
      absQ r = absQ t - absQ x * absQ p + absQ x' * absQ p' ∧ QWF r ∧
      qLimbs r ≤ qLimbs t + qLimbs x + qLimbs p + qLimbs x' + qLimbs p' + 2 ⦄ := by
  unfold sparse.incremental.revalue
  apply WP.spec_bind (q_mul_spec x p hx hp (by omega))
  intro old ⟨ho, hwo, hlo⟩
  apply WP.spec_bind (q_sub_spec t old ht hwo (by omega))
  intro net ⟨hn, hwn, hln⟩
  apply WP.spec_bind (q_mul_spec x' p' hx' hp' (by omega))
  intro fresh ⟨hf, hwf, hlf⟩
  refine spec_mono (q_add_spec net fresh hwn hwf (by omega)) ?_
  rintro r ⟨hv, hw, hl⟩
  exact ⟨by rw [hv, hn, ho, hf], hw, by omega⟩

/-- Single directed edge, in either the primal or transposed incidence list. -/
theorem scatter_spec (s a d : num.Q) (hs : QWF s) (ha : QWF a) (hd : QWF d)
    (hcap : 2 * (qLimbs s + qLimbs a + qLimbs d) + 4 < Usize.max) :
    sparse.incremental.scatter s a d ⦃ r =>
      absQ r = absQ s - absQ a * absQ d ∧ QWF r ∧
      qLimbs r ≤ qLimbs s + qLimbs a + qLimbs d + 1 ⦄ := by
  unfold sparse.incremental.scatter
  apply WP.spec_bind (q_mul_spec a d ha hd (by omega))
  intro ad ⟨hv, hw, hl⟩
  refine spec_mono (q_sub_spec s ad hs hw (by omega)) ?_
  rintro r ⟨he, h, hb⟩
  exact ⟨by rw [he, hv], h, by omega⟩

open exact.sparse.incremental

private def atChange (a : alloc.vec.Vec Change) (i : ℕ) : Change :=
  a.val.getD i ⟨0#usize, .Zero, .Zero, .Zero⟩

private def Valid (cols : Bool) (x : Change) : Prop :=
  if cols then 0 ≤ absQ x.point ∧ 0 ≤ absQ x.margin else absQ x.margin = 0

private def effect (s : Axis) (x : Change) : ℚ :=
  absQ x.point * absQ x.price - absQ (s.point.val.getD x.index.val .Zero) *
    absQ (s.price.val.getD x.index.val .Zero)

private def Bound (x : num.Q) (B : Nat) := QWF x ∧ qLimbs x ≤ B

/-- Full extracted acceptance loop, for either axis. Coordinates need not
    be adjacent or sorted. The sum is over visits, not the entire matrix. -/
private theorem check_spec (s : Axis) (a : alloc.vec.Vec Change) (cols : Bool)
    (total : num.Q) (B : ℕ) (ht : QWF total)
    (hp : ∀ x ∈ s.point.val, Bound x B) (hc : ∀ x ∈ s.price.val, Bound x B)
    (ha : ∀ x ∈ a.val, x.index.val < s.point.val.length ∧ x.index.val < s.price.val.length ∧
      Bound x.point B ∧ Bound x.price B ∧ QWF x.margin)
    (hm : a.val.length < Usize.max)
    (hcap : 2*(qLimbs total + (a.val.length+1)*(4*B+2)) + 4 < Usize.max) :
    Axis.check s a cols total ⦃ r => ∀ p, r = .Established p →
      p.changes = a ∧ QWF p.objective ∧ qLimbs p.objective ≤ qLimbs total + a.val.length*(4*B+2) ∧
      absQ p.objective = absQ total + ∑ i ∈ Finset.range a.val.length, effect s (atChange a i) ∧
      ∀ i < a.val.length, Valid cols (atChange a i) ⦄ := by
  unfold Axis.check Axis.check_loop
  rw [q_clone_eq, ok_bind]
  apply loop.spec_decr_nat
    (measure := fun st : num.Q × Std.Usize => a.val.length - st.2.val)
    (inv := fun st : num.Q × Std.Usize =>
      st.2.val ≤ a.val.length ∧ QWF st.1 ∧
      qLimbs st.1 ≤ qLimbs total + st.2.val*(4*B+2) ∧
      absQ st.1 = absQ total + ∑ i ∈ Finset.range st.2.val, effect s (atChange a i) ∧
      ∀ i < st.2.val, Valid cols (atChange a i))
  · rintro ⟨t,i⟩ ⟨hle, htw, htl, hv, hprev⟩
    dsimp only at *
    unfold Axis.check_loop.body
    by_cases hlt : i < alloc.vec.Vec.len a
    · rw [ite_eq_left hlt]
      have hi : i.val < a.val.length := by simpa [alloc.vec.Vec.len] using hlt
      have he : atChange a i.val = a.val[i.val] := List.getD_eq_getElem _ _ hi
      let x := a.val[i.val]
      obtain ⟨i₁, i₂, ⟨hx, hxl⟩, ⟨hprice, hpl⟩, hmarg⟩ := ha x (List.getElem_mem hi)
      obtain ⟨h₁, l₁⟩ := hp _ (List.getElem_mem i₁)
      obtain ⟨h₂, l₂⟩ := hc _ (List.getElem_mem i₂)
      have hg := Nat.mul_le_mul_right (4*B+2) hle
      rw [Nat.add_mul, Nat.one_mul] at hcap
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec a i hi)]
      simp only [ok_bind]
      by_cases isCol : cols = true
      case' pos =>
        rw [ite_eq_left isCol]
        apply WP.spec_bind (q_is_negative_spec x.point hx)
        intro neg hn
        by_cases hneg : neg = true
        · rw [ite_eq_left hneg]
          apply WP.spec_bind (q_neg_spec _ hx)
          intro v _
          simp
        rw [ite_eq_right hneg]
        apply WP.spec_bind (q_is_negative_spec x.margin hmarg)
        intro neg' hn'
        by_cases hneg' : neg' = true
        · rw [ite_eq_left hneg']
          apply WP.spec_bind (q_neg_spec _ hmarg)
          intro v _
          simp
        rw [ite_eq_right hneg']
        have hvalid : Valid cols x := by
          rw [Valid, ite_eq_left isCol]
          exact ⟨le_of_not_gt (fun w => hneg (hn.mpr w)), le_of_not_gt (fun w => hneg' (hn'.mpr w))⟩
      case' neg =>
        rw [ite_eq_right isCol]
        apply WP.spec_bind (q_is_zero_spec x.margin hmarg)
        intro z hz
        by_cases hzero : z = true
        case neg =>
          rw [ite_eq_right hzero]
          apply WP.spec_bind (q_abs_spec _ hmarg)
          intro v _
          simp
        rw [ite_eq_left hzero]
        have hvalid : Valid cols x := by
          rw [Valid, ite_eq_right isCol]
          exact hz.mp hzero
      all_goals
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec s.point x.index i₁)]
        simp only [ok_bind]
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec s.price x.index i₂)]
        simp only [ok_bind]
        apply WP.spec_bind (revalue_spec _ _ _ _ _ htw h₁ h₂ hx hprice (by omega))
        intro updated ⟨hu, huw, hul⟩
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro next hnxt
        have hnv : next.val = i.val + 1 := by simpa using hnxt
        rw [spec_ok]
        dsimp only
        rw [hnv, Nat.add_mul, Nat.one_mul]
        refine ⟨⟨by omega, huw, by omega, ?_, ?_⟩, by omega⟩
        · rw [hu, hv, Finset.sum_range_succ, he]
          change _ = _ + (_ + effect s x)
          rw [effect, List.getD_eq_getElem _ _ i₁, List.getD_eq_getElem _ _ i₂]
          ring
        · intro j hj
          by_cases hji : j < i.val
          · exact hprev j hji
          have hj' : j = i.val := by omega
          rw [hj', he]
          exact hvalid
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = a.val.length := by
        have : ¬ i.val < a.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      rw [hend] at hv hprev htl
      intro p h
      cases h
      exact ⟨rfl,htw,htl,hv,hprev⟩
  · simp [ht]

/-- A journal is in bounds for the original axis; every write preserves the
    lengths, edge list and scratch index. -/
private def writeCell (s : Axis) (x : Change) : Axis :=
  { s with point := s.point.set x.index x.point, price := s.price.set x.index x.price,
           margin := s.margin.set x.index x.margin }

private def written (s : Axis) (a : alloc.vec.Vec Change) : ℕ → Axis
  | 0 => s
  | i+1 => writeCell (written s a i) (atChange a i)

private theorem index_mut (values : alloc.vec.Vec num.Q) (index : Std.Usize)
    (hi : index.val < values.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice num.Q) values index =
      ok (values.val[index.val]'hi, values.set index) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  obtain ⟨⟨_, _⟩, hok, hvalue, hback⟩ := exists_ok_of_spec (alloc.vec.Vec.index_mut_usize_spec values index hi)
  rw [hok, hvalue, hback]

private theorem commit_spec (s : Axis) (a : alloc.vec.Vec Change)
    (h : ∀ x ∈ a.val, x.index.val < s.point.val.length ∧ x.index.val < s.price.val.length ∧
      x.index.val < s.margin.val.length) (hm : a.val.length < Usize.max) :
    Axis.commit s (alloc.vec.Vec.deref a) ⦃ r => r = written s a a.val.length ⦄ := by
  unfold Axis.commit Axis.commit_loop
  apply loop.spec_decr_nat
    (measure := fun st : Axis × Std.Usize => a.val.length - st.2.val)
    (inv := fun st : Axis × Std.Usize => st.2.val ≤ a.val.length ∧ st.1 = written s a st.2.val ∧
      st.1.point.val.length = s.point.val.length ∧ st.1.price.val.length = s.price.val.length ∧
      st.1.margin.val.length = s.margin.val.length)
  · rintro ⟨t,i⟩ ⟨hle, ht, hpt, hpr, hmg⟩
    dsimp only at *
    unfold Axis.commit_loop.body
    by_cases hlt : i < Slice.len (alloc.vec.Vec.deref a)
    · rw [ite_eq_left hlt]
      have hi : i.val < a.val.length := by simpa [alloc.vec.Vec.deref,Slice.len] using hlt
      let x := a.val[i.val]
      obtain ⟨i₁, i₂, i₃⟩ := h x (List.getElem_mem hi)
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec (alloc.vec.Vec.deref a) i (by simpa [alloc.vec.Vec.deref] using hi))]
      simp only [ok_bind, q_clone_eq, alloc.vec.Vec.deref, Slice.from_val]
      rw [index_mut t.point x.index (by omega)]
      simp only [ok_bind]
      rw [index_mut t.price x.index (by omega)]
      simp only [ok_bind]
      rw [index_mut t.margin x.index (by omega)]
      simp only [ok_bind]
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
      intro next hn
      have hnv : next.val = i.val + 1 := by simpa using hn
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_, ?_, ?_, ?_⟩, by omega⟩
      · rw [hnv, written, atChange, List.getD_eq_getElem _ _ hi, ← ht]
        rfl
      all_goals simp [alloc.vec.Vec.set_val_eq,hpt,hpr,hmg]
    · rw [ite_eq_right hlt,spec_ok]
      have hh : i.val = a.val.length := by
        have : ¬ i.val < a.val.length := by simpa [alloc.vec.Vec.deref, Slice.len] using hlt
        omega
      rw [ht,hh]
  · simp [written]

private def editIndex (e : Slice (Std.Usize × num.Q)) (i : ℕ) :=
  (e.val.getD i (0#usize,.Zero)).1.val

/-- Successful admission requires *all* coordinates in range, with no
    coordinate receiving a second replacement. -/
private theorem ordered_spec (e : Slice (Std.Usize × num.Q)) (len : Std.Usize)
    (hsize : e.val.length < Usize.max) :
    ordered e len ⦃ b => b = true → ∀ i < e.val.length,
      editIndex e i < len.val ∧ (0 < i → editIndex e (i-1) < editIndex e i) ⦄ := by
  unfold ordered ordered_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => e.val.length - i.val)
    (inv := fun i : Std.Usize => i.val ≤ e.val.length ∧ ∀ j < i.val,
      editIndex e j < len.val ∧ (0 < j → editIndex e (j-1) < editIndex e j))
  · intro i ⟨hle,hprev⟩
    unfold ordered_loop.body
    by_cases hlt : i < Slice.len e
    · rw [ite_eq_left hlt]
      have hi : i.val < e.val.length := by simpa [Slice.len] using hlt
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec e i hi)]
      simp only [ok_bind]
      generalize hpair : e.val[i.val] = pair
      obtain ⟨j₁,v₁⟩ := pair
      by_cases hout : len.val ≤ j₁.val
      · simp [hout]
      simp [hout]
      have hib : editIndex e i.val < len.val := by
        rw [editIndex,List.getD_eq_getElem _ _ hi,hpair]
        exact lt_of_not_ge hout
      by_cases hp : 0 < i.val
      case' pos =>
        rw [ite_eq_left hp]
        apply WP.spec_bind (Usize.sub_spec (x := i) (y := 1#usize) (by simp; omega))
        intro prev hsub
        have hpv : prev.val = i.val - 1 := by simp at hsub; exact hsub.1
        have hpi : prev.val < e.val.length := by omega
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec e prev hpi)]
        simp only [ok_bind]
        generalize hprior : e.val[prev.val] = prior
        obtain ⟨j₂,v₂⟩ := prior
        by_cases hbad : j₁.val ≤ j₂.val
        · simp [hbad]
        simp [hbad]
        have hstep : 0 < i.val → editIndex e (i.val-1) < editIndex e i.val := by
          intro _
          rw [← hpv,editIndex,editIndex,List.getD_eq_getElem _ _ hpi,List.getD_eq_getElem _ _ hi,hprior,hpair]
          exact lt_of_not_ge hbad
      case' neg =>
        rw [ite_eq_right hp]
        have hp' : ¬ i.val > 0 := by simpa using hp
        have hstep : 0 < i.val → editIndex e (i.val-1) < editIndex e i.val := by omega
      all_goals
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro next hn
        have hnv : next.val = i.val + 1 := by simpa using hn
        rw [spec_ok]
        refine ⟨by omega, ?_, by omega⟩
        intro j hj
        by_cases hj' : j < i.val
        · exact hprev j hj'
        have he : j = i.val := by omega
        rw [he]; exact ⟨hib,hstep⟩
    · rw [ite_eq_right hlt,spec_ok]
      have hh : i.val = e.val.length := by
        have : ¬ i.val < e.val.length := by simpa [Slice.len] using hlt
        omega
      rw [hh] at hprev
      exact fun _ => hprev
  · simp

/-- Arithmetic footprint needed to evaluate a staged journal. All proofs
    below keep machine capacity distinct from economic restrictions. -/
structure Fits (s : Axis) (a : alloc.vec.Vec Change) (B : ℕ) : Prop where
  points : ∀ x ∈ s.point.val, Bound x B
  prices : ∀ x ∈ s.price.val, Bound x B
  cells : ∀ x ∈ a.val, x.index.val < s.point.val.length ∧ x.index.val < s.price.val.length ∧
      Bound x.point B ∧ Bound x.price B ∧ QWF x.margin
  margins : ∀ x ∈ a.val, x.index.val < s.margin.val.length
  size : a.val.length < Usize.max

private theorem Fits.commit (s : Axis) (a : alloc.vec.Vec Change) (B : ℕ) (h : Fits s a B) :
    Axis.commit s (alloc.vec.Vec.deref a) ⦃ r => r = written s a a.val.length ⦄ := by
  apply commit_spec _ _ _ h.size
  intro x hx
  exact ⟨(h.cells x hx).1,(h.cells x hx).2.1,h.margins x hx⟩

def InOrder (e : Slice (Std.Usize × num.Q)) (n : Std.Usize) :=
  ∀ i < e.val.length, editIndex e i < n.val ∧ (0 < i → editIndex e (i-1) < editIndex e i)

def Assessed (s : Axis) (a : alloc.vec.Vec Change) (cols : Bool) (old value : ℚ) :=
  (∀ i < a.val.length, Valid cols (atChange a i)) ∧
  value = old + ∑ i ∈ Finset.range a.val.length, effect s (atChange a i)

set_option maxHeartbeats 1200000 in
/-- Executable publication boundary. The two stage results are the actual
    outputs of the extracted scatter calls. This theorem checks their use,
    not the construction of the incidence lists. No successful caller can
    publish just one side, an old cut, a residual violation or a nonzero gap. -/
theorem advance_spec (s : Certified) (d : Delta) (r c : Axis)
    (rs cs : alloc.vec.Vec Change) (B : ℕ)
    (hr : Axis.stage s.rows d.dual d.bounds s.columns d.primal = ok (rs,r))
    (hc : Axis.stage s.columns d.primal d.costs r d.dual = ok (cs,c))
    (fr : Fits r rs B) (fc : Fits c cs B) (ht : QWF s.objective)
    (hp : d.primal.val.length < Usize.max) (hd : d.dual.val.length < Usize.max)
    (hb : d.bounds.val.length < Usize.max) (ho : d.costs.val.length < Usize.max)
    (hcap : 2 * (2*qLimbs s.objective + (rs.val.length+1)*(4*B+2) +
      (cs.val.length+1)*(4*B+2)) + 4 < Usize.max) :
    Certified.advance s d ⦃ out => ∀ v afterState, out = (.Established v,afterState) →
      s.revision = d.from ∧ d.from < d.to ∧
      InOrder d.primal s.matrix.columns ∧ InOrder d.costs s.matrix.columns ∧
      InOrder d.dual s.matrix.rows ∧ InOrder d.bounds s.matrix.rows ∧
      afterState = { s with rows := written r rs rs.val.length, columns := written c cs cs.val.length, revision := d.to, objective := v } ∧
      QWF v ∧ Assessed r rs false (absQ s.objective) (absQ v) ∧
      Assessed c cs true (absQ s.objective) (absQ v) ⦄ := by
  unfold Certified.advance
  by_cases hrev : s.revision = d.from
  case neg => simp [hrev]
  rw [hrev, bne_self_eq_false, ite_eq_right (by decide)]
  by_cases hlate : d.to ≤ d.from
  · rw [ite_eq_left hlate]; simp
  rw [ite_eq_right hlate]
  apply WP.spec_bind (ordered_spec _ s.matrix.columns hp)
  intro p hp'
  by_cases ep : p = true
  case neg => rw [ite_eq_right ep]; simp
  rw [ite_eq_left ep]
  apply WP.spec_bind (ordered_spec _ s.matrix.columns ho)
  intro cost ho'
  by_cases eo : cost = true
  case neg => rw [ite_eq_right eo]; simp
  rw [ite_eq_left eo]
  apply WP.spec_bind (ordered_spec _ s.matrix.rows hd)
  intro dual hd'
  by_cases ed : dual = true
  case neg => rw [ite_eq_right ed]; simp
  rw [ite_eq_left ed]
  apply WP.spec_bind (ordered_spec _ s.matrix.rows hb)
  intro bounds hb'
  by_cases eb : bounds = true
  case neg => rw [ite_eq_right eb]; simp
  rw [ite_eq_left eb,hr,ok_bind]
  apply WP.spec_bind (check_spec r rs false s.objective B ht fr.points fr.prices fr.cells fr.size (by omega))
  intro row hrow
  cases row with
  | Refuted => simp
  | Rejected => simp
  | Established a =>
    obtain ⟨ear, wa, la, ea, va⟩ := hrow a rfl
    simp only [hc,ok_bind]
    apply WP.spec_bind (check_spec c cs true s.objective B ht fc.points fc.prices fc.cells fc.size (by omega))
    intro col hcol
    cases col with
    | Refuted => simp
    | Rejected => simp
    | Established b =>
      obtain ⟨ebc, wb, lb, ev, vb⟩ := hcol b rfl
      have hroom : 2 * (qLimbs b.objective + qLimbs a.objective) + 4 < Usize.max := by
        simp only [Nat.add_mul, Nat.one_mul] at hcap
        omega
      apply WP.spec_bind (q_sub_spec _ _ wb wa hroom)
      intro gap ⟨eg, wg, _⟩
      apply WP.spec_bind (q_is_zero_spec gap wg)
      intro zero hz
      by_cases hzero : zero = true
      case neg =>
        rw [ite_eq_right hzero]
        apply WP.spec_bind (q_abs_spec _ wg)
        intro v _
        simp
      have eq := hz.mp hzero
      rw [eg] at eq
      have same := sub_eq_zero.mp eq
      rw [ite_eq_left hzero, ebc, ear]
      apply WP.spec_bind (Fits.commit c cs B fc)
      rintro _ rfl
      apply WP.spec_bind (Fits.commit r rs B fr)
      rintro _ rfl
      rw [q_clone_eq,ok_bind,spec_ok]
      intro v afterState he
      cases he
      exact ⟨trivial,lt_of_not_ge hlate,hp' ep,ho' eo,hd' ed,hb' eb,rfl,wb,
        ⟨va,same.trans ea⟩,⟨vb,ev⟩⟩

section Transport
variable {I J : Type} [Fintype I] [Fintype J]

/-- Outside the patch the point, price and every incident contribution are
    unchanged. This condition allows a superset of the minimal support. -/
def Covers (A : I → J → ℚ) (s : Finset I) (p p' v v' : I → ℚ) (u u' : J → ℚ) : Prop :=
  ∀ i, i ∉ s → p i = p' i ∧ v i = v' i ∧ ∀ j, A i j ≠ 0 → u j = u' j

def updated (s : Finset I) (total : ℚ) (v p v' p' : I → ℚ) : ℚ :=
  total + ∑ i ∈ s, (v' i * p' i - v i * p i)

def residual (A : I → J → ℚ) (p p' : I → ℚ) (u u' : J → ℚ) (i : I) : ℚ :=
  p i - rowValue A u i + (p' i - p i) - ∑ j, A i j * (u' j - u j)

omit [Fintype J] in
theorem updated_eq (A : I → J → ℚ) (s : Finset I) (p p' v v' : I → ℚ) (u u' : J → ℚ)
    (h : Covers A s p p' v v' u u') :
    updated s (dot v p) v p v' p' = dot v' p' := by
  have he : ∑ i ∈ s, (v' i * p' i - v i * p i) =
      ∑ i, (v' i * p' i - v i * p i) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    obtain ⟨hp, hv, _⟩ := h i hi
    rw [hv, hp, sub_self]
  unfold updated dot
  rw [he, Finset.sum_sub_distrib]
  ring

omit [Fintype I] in
theorem residual_eq (A : I → J → ℚ) (p p' : I → ℚ) (u u' : J → ℚ) (i : I) :
    residual A p p' u u' i = p' i - rowValue A u' i := by
  simp only [residual, rowValue, mul_sub, Finset.sum_sub_distrib]
  ring

omit [Fintype I] in
theorem untouched (A : I → J → ℚ) (s : Finset I) (p p' v v' : I → ℚ) (u u' : J → ℚ)
    (h : Covers A s p p' v v' u u') (i : I) (hi : i ∉ s) :
    rowValue A u' i = rowValue A u i := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases ha : A i j = 0
  · rw [ha, zero_mul, zero_mul]
  · rw [(h i hi).2.2 j ha]

/-- Replay of either touched set suffices. Equality of the two updated
    objectives beats every feasible competitor, including never-edited ones.
    In particular no positivity, rank or nondegeneracy assumption on A. -/
theorem incremental_optimal (A : I → J → ℚ) (b b' y y' : I → ℚ) (c c' x x' : J → ℚ)
    (rows : Finset I) (cols : Finset J) (total : ℚ)
    (hp : PrimalFeasible A b x) (hd : DualFeasible A c y)
    (px : total = dot x c) (dy : total = dot y b)
    (hr : Covers A rows b b' y y' x x')
    (hc : Covers (fun j i => A i j) cols c c' x x' y y')
    (er : ∀ i ∈ rows, residual A b b' x x' i = 0)
    (ec : ∀ j ∈ cols, 0 ≤ x' j ∧ 0 ≤ residual (fun j i => A i j) c c' y y' j)
    (gap : updated cols total x c x' c' = updated rows total y b y' b') :
    PrimalFeasible A b' x' ∧ DualFeasible A c' y' ∧
    updated cols total x c x' c' = dot c' x' ∧
    ∀ z, PrimalFeasible A b' z → dot c' x' ≤ dot c' z := by
  have primal : PrimalFeasible A b' x' := by
    constructor
    · intro j
      by_cases hj : j ∈ cols
      · exact (ec j hj).1
      · rw [← (hc j hj).2.1]; exact hp.1 j
    · intro i
      by_cases hi : i ∈ rows
      · have e := er i hi
        rw [residual_eq] at e
        exact (sub_eq_zero.mp e).symm
      · rw [untouched _ _ _ _ _ _ _ _ hr i hi, hp.2, (hr i hi).1]
  have dual : DualFeasible A c' y' := by
    intro j
    change rowValue (fun j i => A i j) y' j ≤ c' j
    by_cases hj : j ∈ cols
    · have e := (ec j hj).2
      rw [residual_eq] at e
      exact sub_nonneg.mp e
    · rw [untouched _ _ _ _ _ _ _ _ hc j hj, ← (hc j hj).1]; exact hd j
  have value : updated cols total x c x' c' = dot c' x' := by
    rw [px, updated_eq _ _ _ _ _ _ _ _ hc]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  have exactGap : dot c' x' = dot y' b' := by
    rw [← value, gap, dy, updated_eq _ _ _ _ _ _ _ _ hr]
  exact ⟨primal, dual, value, (zero_gap_optimal A b' y' c' x' primal dual exactGap).2⟩

end Transport
end SemArb.Realization.SparseIncremental
