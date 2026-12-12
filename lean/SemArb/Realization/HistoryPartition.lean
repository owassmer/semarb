import Exact.Funs
import SemArb.World.HistoryPartition

/-! The extracted checker compares each window to a common ordered ledger,
including absence. This implies equality on every overlap. It does not turn
an unverified claim of publisher authority into a coverage witness. -/
set_option autoImplicit false
namespace SemArb.Realization.HistoryPartition
open Aeneas Aeneas.Std Aeneas.Std.WP Result exact conservation.partition
open SemArb.World.HistoryPartition

private theorem index_ok {T : Type} {m : Result T} {x : T}
    (h : m ⦃ r => r = x ⦄) : m = ok x := by
  cases hm : m <;> simp_all

private theorem bind_ok {α β : Type} (a : α) (f : α → Result β) :
    (do let x ← ok a; f x) = f a := Aeneas.Std.bind_tc_ok a f

private theorem extend {P : Nat → Prop} {i : Nat} (h : ∀ k, k < i → P k) (p : P i) :
    ∀ k, k < i+1 → P k := by
  intro k hk
  by_cases he : k = i
  · exact he.symm ▸ p
  · exact h k (by omega)

def entry (l : List Entry) (i : Nat) := l.getD i ⟨0#u64,0#usize,0#u64⟩
def earlier (a b : Entry) : Prop := a.effective < b.effective ∨
    (a.effective = b.effective ∧ a.occurrence < b.occurrence)

theorem before_spec (a b : Entry) : before a b ⦃ r => r = true ↔ earlier a b ⦄ := by
  unfold before earlier
  split <;> try split
  all_goals simp_all [spec_ok]

theorem same_spec (a b : Entry) : same a b ⦃ r => r = true ↔ a = b ⦄ := by
  cases a; cases b
  simp only [same, Entry.mk.injEq]
  split <;> try split
  all_goals simp_all [spec_ok]

def Eligible (r : Request) (w : Window) (c : Nat) : Prop :=
    w.scope = r.scope ∧ r.start ≤ w.start ∧ w.start.val ≤ c ∧ w.start < w.end ∧
    w.end ≤ r.end ∧ w.issued ≤ r.as_of ∧ r.as_of ≤ w.stable_through ∧
    w.observed < r.through ∧ w.version = w.active_version

theorem window_spec (r : Request) (w : Window) (c : Std.U64) :
    valid_window r w c ⦃ b => b = true ↔ Eligible r w c.val ⦄ := by
  unfold valid_window Eligible
  repeat' split
  all_goals simp_all [spec_ok]

def Correct (r : Request) (l : Slice Entry) (p : Slice Std.Usize) (i : Nat) : Prop :=
  let e := entry l.val i
  r.start ≤ e.effective ∧ e.effective < r.end ∧ e.occurrence.val < p.val.length ∧
    (p.val.getD e.occurrence.val 0#usize).val = i ∧
    (0 < i → earlier (entry l.val (i-1)) e)

def Ordered (r : Request) (l : Slice Entry) (p : Slice Std.Usize) : Prop :=
  l.val.length = p.val.length ∧ ∀ i, i < l.val.length → Correct r l p i

private theorem ledger_spec (r : Request) (l : Slice Entry) (p : Slice Std.Usize)
    (len : l.val.length < Usize.max) :
    valid_ledger r l p ⦃ b => b = true ↔ Ordered r l p ⦄ := by
  unfold valid_ledger Ordered
  by_cases hp : Slice.len l = Slice.len p
  · have he : l.val.length = p.val.length := by simpa [Slice.len] using congrArg UScalar.val hp
    simp only [hp,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,he.symm,true_and]
    unfold valid_ledger_loop
    apply loop.spec_decr_nat (measure := fun i : Std.Usize => l.val.length - i.val)
      (inv := fun i : Std.Usize => i.val ≤ l.val.length ∧ ∀ k, k < i.val → Correct r l p k)
    · intro i ⟨hi,h⟩
      unfold valid_ledger_loop.body
      by_cases hlt : i < Slice.len l
      · rw [ite_eq_left hlt]
        have il : i.val < l.val.length := by simpa [Slice.len] using hlt
        rw [index_ok (Slice.index_usize_spec l i il)]
        simp only [bind_ok]
        have e : entry l.val i.val = l.val[i.val]'il := List.getD_eq_getElem _ _ il
        rw [← e]
        let x := entry l.val i.val
        have fail (hn : ¬ Correct r l p i.val) : ¬ ∀ j, j < l.val.length → Correct r l p j :=
          fun hall => hn (hall _ il)
        by_cases small : x.effective < r.start
        · rw [ite_eq_left small,spec_ok]; simp only [Bool.false_eq_true,false_iff]
          exact fail (fun a => (not_lt_of_ge a.1) small)
        rw [ite_eq_right small]
        by_cases large : x.effective ≥ r.end
        · rw [ite_eq_left large,spec_ok]; simp only [Bool.false_eq_true,false_iff]
          exact fail (fun a => (not_lt_of_ge large) a.2.1)
        rw [ite_eq_right large]
        by_cases outside : x.occurrence ≥ Slice.len p
        · rw [ite_eq_left outside,spec_ok]; simp only [Bool.false_eq_true,false_iff]
          exact fail (fun a => (not_lt_of_ge outside) (by simpa [Slice.len,x] using a.2.2.1))
        rw [ite_eq_right outside]
        have pos : x.occurrence.val < p.val.length := by simpa [Slice.len] using lt_of_not_ge outside
        rw [index_ok (Slice.index_usize_spec p x.occurrence pos)]
        simp only [bind_ok]
        have atPos : p.val.getD x.occurrence.val 0#usize = p.val[x.occurrence.val]'pos :=
          List.getD_eq_getElem _ _ _
        by_cases mis : p.val[x.occurrence.val]'pos != i
        · rw [ite_eq_left mis,spec_ok]; simp only [Bool.false_eq_true,false_iff]
          apply fail; intro a
          have ee : (p.val.getD x.occurrence.val 0#usize).val = i.val := a.2.2.2.1
          rw [atPos] at ee
          simp [UScalar.eq_of_val_eq ee] at mis
        rw [ite_eq_right mis]
        have pe : p.val[x.occurrence.val]'pos = i := UScalar.eq_of_val_eq (by simpa using mis)
        have good (pr : 0 < i.val → earlier (entry l.val (i.val-1)) x) : Correct r l p i.val :=
          ⟨le_of_not_gt small,lt_of_not_ge large,pos,by change (p.val.getD x.occurrence.val _).val = _; rw [atPos,pe],pr⟩
        by_cases nonzero : i > 0#usize
        · rw [ite_eq_left nonzero]
          apply WP.spec_bind (Usize.sub_spec (x:=i) (y:=1#usize) (by scalar_tac))
          intro k hk
          have ke : k.val = i.val-1 := by scalar_tac
          have kl : k.val < l.val.length := by omega
          rw [index_ok (Slice.index_usize_spec l k kl)]
          simp only [bind_ok]
          have ek : entry l.val k.val = l.val[k.val]'kl := List.getD_eq_getElem _ _ _
          rw [← ek,ke]
          apply WP.spec_bind (before_spec _ _)
          intro cond hc
          by_cases ok : cond = true
          · rw [ite_eq_left ok]
            apply WP.spec_bind (Usize.add_spec (x:=i) (y:=1#usize) (by scalar_tac))
            intro j hj
            have je : j.val = i.val+1 := by simpa using hj
            rw [spec_ok]; exact ⟨⟨by omega,je.symm ▸ extend h (good (fun _ => hc.mp ok))⟩,by omega⟩
          · rw [ite_eq_right ok,spec_ok]; simp only [Bool.false_eq_true,false_iff]
            exact fail fun a => ok (hc.mpr (a.2.2.2.2 (by scalar_tac)))
        · rw [ite_eq_right nonzero]
          apply WP.spec_bind (Usize.add_spec (x:=i) (y:=1#usize) (by scalar_tac))
          intro j hj
          have je : j.val = i.val+1 := by simpa using hj
          rw [spec_ok]; exact ⟨⟨by omega,je.symm ▸ extend h (good (by scalar_tac))⟩,by omega⟩
      · rw [ite_eq_right hlt,spec_ok]
        have heq : i.val = l.val.length := by scalar_tac
        rw [heq] at h
        exact ⟨fun _ => h,fun _ => rfl⟩
    · simp
  · have hn : l.val.length ≠ p.val.length := fun h => hp (UScalar.eq_of_val_eq (by simpa [Slice.len] using h))
    simp [hp,hn]


def Left (l : Slice Entry) (w : Window) : Prop :=
  w.first.val ≤ l.val.length ∧ (0 < w.first.val → (entry l.val (w.first.val-1)).effective < w.start)

def Row (l : Slice Entry) (w : Window) (j : Nat) : Prop :=
  let i := w.first.val+j
  let x := entry l.val i
  i < l.val.length ∧ w.start ≤ x.effective ∧ x.effective < w.end ∧ x = entry w.entries.val j

def Segment (l : Slice Entry) (w : Window) : Prop :=
  (∀ j, j < w.entries.val.length → Row l w j) ∧
  (w.first.val + w.entries.val.length < l.val.length →
    w.end ≤ (entry l.val (w.first.val + w.entries.val.length)).effective)

private theorem first_spec (l : Slice Entry) (w : Window) :
    first_at l w ⦃ b => b = true ↔ Left l w ⦄ := by
  unfold first_at Left
  by_cases hf : w.first ≤ Slice.len l
  · rw [ite_eq_left hf]
    have hn : w.first.val ≤ l.val.length := by simpa [Slice.len] using hf
    by_cases h : w.first = 0#usize
    · simp [h]
    rw [ite_eq_right h]
    apply WP.spec_bind (Usize.sub_spec (x:=w.first) (y:=1#usize) (by scalar_tac))
    intro k hk
    have kv : k.val = w.first.val-1 := by scalar_tac
    have kp : 0 < w.first.val := by scalar_tac
    have kl : k.val < l.val.length := by omega
    rw [index_ok (Slice.index_usize_spec l k kl)]
    have e : entry l.val k.val = l.val[k.val]'kl := List.getD_eq_getElem _ _ _
    simp only [bind_ok,spec_ok,← e,hn,kp,true_implies,true_and,decide_eq_true_eq]
    rw [kv]
  · have hn : ¬w.first.val ≤ l.val.length := by simpa [Slice.len] using hf
    simp [hf,hn]

private theorem restriction_spec (l : Slice Entry) (w : Window)
    (len : l.val.length < Usize.max) (vlen : w.entries.val.length < Usize.max) :
    matches_window l w ⦃ b => b = true ↔ Left l w ∧ Segment l w ⦄ := by
  unfold matches_window
  apply WP.spec_bind (first_spec l w)
  intro first hf
  by_cases h : first = true
  · rw [ite_eq_left h]
    have left := hf.mp h
    simp only [left,true_and]
    unfold matches_window_loop
    apply loop.spec_decr_nat
      (measure := fun st : Std.Usize × Std.Usize => w.entries.val.length - st.2.val)
      (inv := fun st : Std.Usize × Std.Usize => st.1.val = w.first.val + st.2.val ∧
        st.1.val ≤ l.val.length ∧ st.2.val ≤ w.entries.val.length ∧ ∀ j, j < st.2.val → Row l w j)
    · rintro ⟨i,j⟩ ⟨eq,le,ltj,done⟩
      dsimp only at *
      unfold matches_window_loop.body
      by_cases hj : j = alloc.vec.Vec.len w.entries
      · rw [ite_eq_left hj]
        have je : j.val = w.entries.val.length := by simpa [alloc.vec.Vec.len] using congrArg UScalar.val hj
        rw [je] at eq done
        by_cases hi : i = Slice.len l
        · rw [ite_eq_left hi,spec_ok]
          have he : i.val = l.val.length := by simpa [Slice.len] using congrArg UScalar.val hi
          exact ⟨fun _ => ⟨done,by omega⟩,fun _ => rfl⟩
        rw [ite_eq_right hi]
        have il : i.val < l.val.length := by scalar_tac
        rw [index_ok (Slice.index_usize_spec l i il)]
        have e : entry l.val i.val = l.val[i.val]'il := List.getD_eq_getElem _ _ _
        simp only [bind_ok,spec_ok,decide_eq_true_eq,← e,Segment,← eq]
        exact ⟨fun a => ⟨done,fun _ => a⟩,fun a => a.2 il⟩
      rw [ite_eq_right hj]
      have jl : j.val < w.entries.val.length := by scalar_tac
      have bad (hn : ¬Row l w j.val) : ¬Segment l w := fun a => hn (a.1 _ jl)
      by_cases hi : i ≥ Slice.len l
      · rw [ite_eq_left hi,spec_ok]; simp only [Bool.false_eq_true,false_iff]
        have : i.val ≥ l.val.length := by simpa [Slice.len] using hi
        exact bad (fun a => by have := a.1; omega)
      rw [ite_eq_right hi]
      have il : i.val < l.val.length := by simpa [Slice.len] using lt_of_not_ge hi
      rw [index_ok (Slice.index_usize_spec l i il)]
      have e : entry l.val i.val = l.val[i.val]'il := List.getD_eq_getElem _ _ _
      simp only [bind_ok,← e]
      rw [eq]
      let x := entry l.val (w.first.val + j.val)
      by_cases lo : x.effective < w.start
      · rw [ite_eq_left lo,spec_ok]; simp only [Bool.false_eq_true,false_iff]
        exact bad fun a => (not_lt_of_ge a.2.1) lo
      rw [ite_eq_right lo]
      by_cases hi' : x.effective ≥ w.end
      · rw [ite_eq_left hi',spec_ok]; simp only [Bool.false_eq_true,false_iff]
        exact bad fun a => (not_lt_of_ge hi') a.2.2.1
      rw [ite_eq_right hi']
      simp only [alloc.vec.Vec.index_slice_index]
      rw [index_ok (alloc.vec.Vec.index_usize_spec w.entries j jl)]
      have ej : entry w.entries.val j.val = w.entries.val[j.val]'jl := List.getD_eq_getElem _ _ _
      simp only [bind_ok,← ej]
      apply WP.spec_bind (same_spec _ _)
      intro yes hy
      by_cases hy' : yes = true
      · rw [ite_eq_left hy']
        apply WP.spec_bind (Usize.add_spec (x:=i) (y:=1#usize) (by scalar_tac))
        intro i' ei
        apply WP.spec_bind (Usize.add_spec (x:=j) (y:=1#usize) (by scalar_tac))
        intro j' ej'
        have ie : i'.val = i.val + 1 := by simpa using ei
        have je : j'.val = j.val + 1 := by simpa using ej'
        have good : Row l w j.val := ⟨by omega,le_of_not_gt lo,lt_of_not_ge hi',hy.mp hy'⟩
        rw [spec_ok]
        dsimp only
        exact ⟨⟨by omega,by omega,by omega,je.symm ▸ extend done good⟩,by omega⟩
      · rw [ite_eq_right hy',spec_ok]; simp only [Bool.false_eq_true,false_iff]
        exact bad fun a => hy' (hy.mpr a.2.2.2)
    · simp [left.1]
  · rw [ite_eq_right h,spec_ok]; simp [mt hf.mpr h]


def stop (ws : Slice Window) (i : Nat) : Nat :=
  if h : i < ws.val.length then (ws.val[i]'h).end.val else 0

def join (r : Request) (ws : Slice Window) (i : Nat) := frontier r.start.val (stop ws) i

def Good (r : Request) (l : Slice Entry) (ws : Slice Window) (i : Nat) : Prop :=
  ∀ h : i < ws.val.length, Eligible r (ws.val[i]'h) (join r ws i) ∧
    Left l (ws.val[i]'h) ∧ Segment l (ws.val[i]'h)

def Full (r : Request) (l : Slice Entry) (p : Slice Std.Usize) (ws : Slice Window) : Prop :=
  r.start < r.end ∧ r.attested < r.through ∧ Ordered r l p ∧
  (∀ i, i < ws.val.length → Good r l ws i) ∧ join r ws ws.val.length = r.end.val

def Verdict (r : Request) (ok : Prop) : certificate.Verdict Std.U64 → Prop
  | .Established cut => cut = r.attested ∧ ok
  | .Rejected why => ¬ok ∧ (why = .IncompleteHistory ∨ why = .AccountConflict)
  | .Refuted _ _ _ => False

private theorem update_spec (a b : Std.U64) :
    (if a < b then Result.ok b else Result.ok a) ⦃ c => c.val = max a.val b.val ⦄ := by
  split <;> rw [spec_ok] <;> scalar_tac

/-- Total refinement. The caller supplies representable slices, not success,
    that a window exists or that the requested coverage is possible. -/
theorem check_history_partition_spec (r : Request) (l : Slice Entry)
    (p : Slice Std.Usize) (ws : Slice Window) (len : l.val.length < Usize.max)
    (wl : ws.val.length < Usize.max)
    (el : ∀ w ∈ ws.val, w.entries.val.length < Usize.max) :
    check_history_partition r l p ws ⦃ result => Verdict r (Full r l p ws) result ⦄ := by
  unfold check_history_partition
  by_cases empty : r.start ≥ r.end
  · rw [ite_eq_left empty,spec_ok]; exact ⟨fun a => (not_lt_of_ge empty) a.1, Or.inl rfl⟩
  rw [ite_eq_right empty]
  by_cases late : r.attested ≥ r.through
  · rw [ite_eq_left late,spec_ok]; exact ⟨fun a => (not_lt_of_ge late) a.2.1, Or.inl rfl⟩
  rw [ite_eq_right late]
  apply WP.spec_bind (ledger_spec r l p len)
  intro valid hv
  by_cases good : valid = true
  · rw [ite_eq_left good]
    unfold check_history_partition_loop
    apply loop.spec_decr_nat
      (measure := fun s : Std.U64 × Std.Usize => ws.val.length - s.2.val)
      (inv := fun s : Std.U64 × Std.Usize => s.2.val ≤ ws.val.length ∧
        s.1.val = join r ws s.2.val ∧ ∀ i, i < s.2.val → Good r l ws i)
    · rintro ⟨c,i⟩ ⟨hi,hc,prev⟩
      dsimp only at *
      unfold check_history_partition_loop.body
      by_cases last : i = Slice.len ws
      · rw [ite_eq_left last]
        have he : i.val = ws.val.length := by simpa [Slice.len] using congrArg UScalar.val last
        rw [he] at hc prev
        by_cases gap : c != r.end
        · rw [ite_eq_left gap,spec_ok]
          refine ⟨fun h => ?_, Or.inl rfl⟩
          have : c = r.end := UScalar.eq_of_val_eq (hc.trans h.2.2.2.2)
          simp [this] at gap
        · rw [ite_eq_right gap,spec_ok]
          exact ⟨rfl,lt_of_not_ge empty,lt_of_not_ge late,hv.mp good,prev,
            hc.symm.trans (by simpa using gap)⟩
      rw [ite_eq_right last]
      have il : i.val < ws.val.length := by scalar_tac
      rw [index_ok (Slice.index_usize_spec ws i il)]
      simp only [bind_ok]
      let w := ws.val[i.val]'il
      apply WP.spec_bind (window_spec r w c)
      intro b hb
      rw [hc] at hb
      by_cases hw : b = true
      · rw [ite_eq_left hw]
        apply WP.spec_bind (restriction_spec l w len (el w (List.getElem_mem il)))
        intro matched hm
        by_cases he : matched = true
        · rw [ite_eq_left he]
          apply WP.spec_bind (update_spec c w.end)
          intro next hnext
          apply WP.spec_bind (Usize.add_spec (x:=i) (y:=1#usize) (by scalar_tac))
          intro j hj
          have je : j.val = i.val + 1 := by simpa using hj
          rw [spec_ok]
          dsimp only
          have ok : Good r l ws i.val := fun _ => ⟨hb.mp hw, hm.mp he⟩
          refine ⟨⟨by omega,?_,je.symm ▸ extend prev ok⟩,by omega⟩
          rw [je,hnext,hc]
          simp [join,frontier,stop,il,w]
        · rw [ite_eq_right he,spec_ok]
          exact ⟨fun h => he (hm.mpr (h.2.2.2.1 i.val il il).2),Or.inr rfl⟩
      · rw [ite_eq_right hw,spec_ok]
        exact ⟨fun h => hw (hb.mpr (h.2.2.2.1 i.val il il).1),Or.inl rfl⟩
    · simp [join,frontier]
  · rw [ite_eq_right good,spec_ok]
    exact ⟨fun a => good (hv.mpr a.2.2.1),Or.inr rfl⟩


variable {r : Request} {l : Slice Entry} {p : Slice Std.Usize} {ws : Slice Window}

/-- Repeated occurrence with a changed effective time cannot enter a second time. -/
theorem unique_occurrence (h : Full r l p ws) (i j : Nat)
    (hi : i < l.val.length) (hj : j < l.val.length)
    (sameId : (entry l.val i).occurrence = (entry l.val j).occurrence) : i = j := by
  have a := (h.2.2.1.2 i hi).2.2.2.1
  have b := (h.2.2.1.2 j hj).2.2.2.1
  rw [sameId] at a
  exact a.symm.trans b

/-- Every keeper instant, including an empty stretch, is covered. -/
theorem no_gap (h : Full r l p ws) (t : Nat) (lo : r.start.val ≤ t) (hi : t < r.end.val) :
    ∃ w ∈ ws.val, w.start.val ≤ t ∧ t < w.end.val := by
  let left := fun i => if h : i < ws.val.length then (ws.val[i]'h).start.val else 0
  rw [← h.2.2.2.2] at hi
  have a (i : Nat) (il : i < ws.val.length) : left i ≤ frontier r.start.val (stop ws) i := by
    simp only [left,dite_eq_left il]
    exact (h.2.2.2.1 i il il).1.2.2.1
  obtain ⟨i,il,ilow,ihigh⟩ := covered r.start.val left (stop ws) _ _ a lo hi
  simp only [left,stop,dite_eq_left il] at ilow ihigh
  exact ⟨_,List.getElem_mem il,ilow,ihigh⟩

/-- A source cannot omit any active ledger entry on its own domain. With Row
in the reverse direction this enforces both presence and absence on overlaps. -/
theorem no_omission (h : Full r l p ws) (k : Nat) (kw : k < ws.val.length)
    (i : Nat) (hi : i < l.val.length)
    (lo : (ws.val[k]'kw).start ≤ (entry l.val i).effective)
    (hu : (entry l.val i).effective < (ws.val[k]'kw).end) :
    ∃ j, j < (ws.val[k]'kw).entries.val.length ∧
      entry (ws.val[k]'kw).entries.val j = entry l.val i := by
  let w := ws.val[k]'kw
  have hw := h.2.2.2.1 k kw kw
  let time := fun i => (entry l.val i).effective.val
  have adj (j : Nat) (hj : j < l.val.length) (hj' : 0 < j) : time (j-1) ≤ time j := by
    have a := (h.2.2.1.2 j hj).2.2.2.2 hj'
    rcases a with a|⟨a,_⟩
    · exact (show time (j-1) < time j from a).le
    · exact le_of_eq (congrArg UScalar.val a)
  obtain ⟨j,hj,e⟩ := complete time l.val.length w.start.val w.end.val w.first.val
    w.entries.val.length adj hw.2.1.1 (fun a => hw.2.1.2 a) (fun a => hw.2.2.2 a) i hi lo hu
  exact ⟨j,hj,((hw.2.2.1 j hj).2.2.2.symm.trans (congrArg (entry l.val) e))⟩

end SemArb.Realization.HistoryPartition
