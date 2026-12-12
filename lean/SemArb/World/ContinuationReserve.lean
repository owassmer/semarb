import SemArb.World.FundingReserves

/-!
# Continuation reserves and segregated-pool solvency

A reserve covers the cash that can still leave a pool. The state can contain outstanding orders,
fee accumulators, variation margin, escrow, or any other fact determining subsequent postings.
An edge carries its actual signed cash debit in each pool: a negative debit is a credit. No
independence, linear fee, nonnegative individual posting, or common currency is assumed.

`Reserve` is a nonnegative potential satisfying the Bellman inequality on every admissible edge.
Its decrease pays for the edge. `cashPath_funded` proves funding through every finite execution
prefix. `finiteReserve` computes the *least* such initial cash for a finite horizon and a finite
declared transition list; `finiteReserve_attained` supplies an adverse path, separately for each
pool. The finite transition list is an exact declared model, never a sampled replacement for an
unbounded or otherwise unrepresented world.

`finiteMaintenanceReserve` includes the maintenance or collateral requirement at each state. It
reuses the cash calculus after adjusting each debit by the change in maintenance. Its exact
least-sufficiency and attainment theorems concern cumulative cash debit *plus* the requirement at
every prefix, so nonnegative cash is never substituted for margin sufficiency.

The implementation obligation is to establish that every possible keeper posting is an edge of
the supplied transition relation. Observing a terminal order status alone does not establish that
all prior fills and fees have posted. Release is justified by the remaining continuations.
-/

set_option autoImplicit false

namespace SemArb.World.ContinuationReserve

variable {S P : Type*}

/-- Every coordinate is one segregated cash or collateral pool in its own accounting unit. -/
abbrev Cash (P : Type*) := P → ℚ

/-- A finite sequence of admissible postings, retaining the exact accumulated signed debit. -/
inductive CashPath (edge : S → Cash P → S → Prop) : S → S → Cash P → Prop
  | nil (s : S) : CashPath edge s s (fun _ => 0)
  | cons {s t u : S} {d c : Cash P} : edge s d t → CashPath edge t u c →
      CashPath edge s u (fun p => d p + c p)

/-- A continuation reserve pays each possible next posting and leaves its successor covered. -/
structure Reserve (edge : S → Cash P → S → Prop) (r : S → Cash P) : Prop where
  nonneg : ∀ s p, 0 ≤ r s p
  step : ∀ s d t, edge s d t → ∀ p, d p + r t p ≤ r s p

/-- The one-step inequality telescopes through every finite interleaving, including credits. -/
theorem cashPath_reserve_bound {edge : S → Cash P → S → Prop} {r : S → Cash P}
    (hr : Reserve edge r) {s t : S} {d : Cash P} (hpath : CashPath edge s t d) :
    ∀ p, d p + r t p ≤ r s p := by
  induction hpath with
  | nil s => intro p; simp
  | @cons s t u d c he hp ih =>
      intro p
      have hs := hr.step s d t he p
      have ht := ih p
      dsimp only
      linarith

/-- Covering the initial reserve leaves the remaining reserve covered after any finite prefix. -/
theorem cashPath_funded {edge : S → Cash P → S → Prop} {r : S → Cash P}
    (hr : Reserve edge r) {s t : S} {d b : Cash P}
    (hcovered : ∀ p, r s p ≤ b p) (hpath : CashPath edge s t d) :
    ∀ p, r t p ≤ b p - d p ∧ 0 ≤ b p - d p := by
  intro p
  have hb := cashPath_reserve_bound hr hpath p
  have hc := hcovered p
  have hn := hr.nonneg t p
  constructor <;> linarith

/-- Restricting the possible continuations preserves an already proved reserve. -/
theorem Reserve.restrict {edge₁ edge₂ : S → Cash P → S → Prop} {r : S → Cash P}
    (hr : Reserve edge₂ r) (hsub : ∀ s d t, edge₁ s d t → edge₂ s d t) :
    Reserve edge₁ r where
  nonneg := hr.nonneg
  step := fun s d t h => hr.step s d t (hsub s d t h)

/-- State-dependent reserves may be replaced after an observed posting. Only the slack after
covering the new continuation reserve can be released; the new relation must still include every
possible later posting. The conclusion includes arbitrary subsequent prefixes. -/
theorem release_funded {edge : S → Cash P → S → Prop} {r : S → Cash P}
    (hr : Reserve edge r) (s : S) (b posted released : Cash P)
    (hrelease : ∀ p, released p ≤ b p - posted p - r s p)
    {t : S} {later : Cash P} (hpath : CashPath edge s t later) :
    ∀ p, r t p ≤ b p - posted p - released p - later p ∧
      0 ≤ b p - posted p - released p - later p := by
  have hc : ∀ p, r s p ≤ b p - posted p - released p := by
    intro p; have := hrelease p; linarith
  exact cashPath_funded hr hc hpath

/-- A list maximum including zero, which is the debit of stopping immediately. -/
def peak : List ℚ → ℚ
  | [] => 0
  | x :: xs => max x (peak xs)

theorem peak_nonneg (xs : List ℚ) : 0 ≤ peak xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact le_trans ih (le_max_right _ _)

theorem le_peak_of_mem {x : ℚ} {xs : List ℚ} (hx : x ∈ xs) : x ≤ peak xs := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_max_left _ _
      · exact le_trans (ih hx) (le_max_right _ _)

theorem peak_le_iff (xs : List ℚ) (b : ℚ) :
    peak xs ≤ b ↔ 0 ≤ b ∧ ∀ x ∈ xs, x ≤ b := by
  induction xs with
  | nil => simp [peak]
  | cons a xs ih =>
      simp only [peak, max_le_iff, ih, List.mem_cons, forall_eq_or_imp]
      tauto

theorem peak_attained (xs : List ℚ) : peak xs = 0 ∨ peak xs ∈ xs := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons a xs ih =>
      by_cases ha : peak xs ≤ a
      · right
        simpa only [peak, max_eq_left ha] using (List.mem_cons_self : a ∈ a :: xs)
      · have hb : a ≤ peak xs := le_of_lt (lt_of_not_ge ha)
        rcases ih with ih | ih
        · left; simpa only [peak, max_eq_right hb] using ih
        · right
          simpa only [peak, max_eq_right hb] using List.mem_cons_of_mem a ih

/-- A finite declared execution tree; each state may have its own list of outgoing postings. -/
abbrev Successors (S P : Type*) := S → List (S × Cash P)

/-- A prefix of at most `n` postings. Stopping early is always a prefix, including at a state
where the complete execution still owes more postings. -/
inductive Within (next : Successors S P) : ℕ → S → S → Cash P → Prop
  | nil (n : ℕ) (s : S) : Within next n s s (fun _ => 0)
  | cons {n : ℕ} {s t u : S} {d c : Cash P} : (t, d) ∈ next s →
      Within next n t u c → Within next (n + 1) s u (fun p => d p + c p)

/-- Exact least initial cash, per pool, needed for every prefix in the finite execution tree. -/
def finiteReserve (next : Successors S P) : ℕ → S → Cash P
  | 0, _, _ => 0
  | n + 1, s, p => peak ((next s).map fun e => e.2 p + finiteReserve next n e.1 p)

theorem finiteReserve_nonneg (next : Successors S P) (n : ℕ) (s : S) (p : P) :
    0 ≤ finiteReserve next n s p := by
  cases n with
  | zero => rfl
  | succ n => exact peak_nonneg _

/-- Least sufficiency: a number covers the computed reserve exactly when it covers *every*
possible prefix debit. This proves both safety and necessity, not merely one-sided conservatism. -/
theorem finiteReserve_le_iff (next : Successors S P) (n : ℕ) (s : S) (p : P) (b : ℚ) :
    finiteReserve next n s p ≤ b ↔
      ∀ t d, Within next n s t d → d p ≤ b := by
  induction n generalizing s b with
  | zero =>
      constructor
      · intro hb t d hpath
        cases hpath
        exact hb
      · intro h
        exact h s (fun _ => 0) (.nil 0 s)
  | succ n ih =>
      constructor
      · intro hb t d hpath
        cases hpath with
        | nil =>
            exact le_trans (finiteReserve_nonneg next (n + 1) s p) hb
        | @cons _ _ v _ debit rest he hp =>
            have hlocal : debit p + finiteReserve next n v p ≤
                finiteReserve next (n + 1) s p :=
              le_peak_of_mem (List.mem_map.mpr ⟨(v, debit), he, rfl⟩)
            have htail := (ih v (finiteReserve next n v p)).mp le_rfl _ _ hp
            dsimp only
            linarith
      · intro h
        apply (peak_le_iff _ b).mpr
        refine ⟨h s (fun _ => 0) (.nil (n + 1) s), ?_⟩
        intro x hx
        obtain ⟨⟨t, d⟩, he, rfl⟩ := List.mem_map.mp hx
        have htail : finiteReserve next n t p ≤ b - d p := by
          apply (ih t (b - d p)).mpr
          intro u c hp
          have hp' := h u (fun p => d p + c p) (.cons he hp)
          linarith
        linarith

/-- A worst prefix exists for each pool. Different segregated pools may attain their maxima on
different paths; summing their balances is not a substitute for these componentwise obligations. -/
theorem finiteReserve_attained (next : Successors S P) (n : ℕ) (s : S) (p : P) :
    ∃ t d, Within next n s t d ∧ d p = finiteReserve next n s p := by
  induction n generalizing s with
  | zero => exact ⟨s, fun _ => 0, .nil 0 s, rfl⟩
  | succ n ih =>
      rcases peak_attained ((next s).map fun e => e.2 p + finiteReserve next n e.1 p) with hz | hm
      · exact ⟨s, fun _ => 0, .nil (n + 1) s, hz.symm⟩
      · obtain ⟨⟨t, d⟩, he, heq⟩ := List.mem_map.mp hm
        obtain ⟨u, c, hp, hc⟩ := ih t
        refine ⟨u, fun p => d p + c p, .cons he hp, ?_⟩
        dsimp only at heq ⊢
        rw [hc]
        exact heq

/-- If available cash is below the reserve, an admissible finite prefix makes that pool negative. -/
theorem finiteReserve_insufficient (next : Successors S P) (n : ℕ) (s : S) (p : P)
    (b : ℚ) (hb : b < finiteReserve next n s p) :
    ∃ t d, Within next n s t d ∧ b - d p < 0 := by
  obtain ⟨t, d, hp, hd⟩ := finiteReserve_attained next n s p
  exact ⟨t, d, hp, by rw [hd]; linarith⟩

/-- The complete funding condition is componentwise, with no conversion or netting of unrelated
accounts or currencies. A transfer is an actual transition, with its source debit and destination
credit posted at the states where each occurs. -/
theorem finiteReserve_funded_iff (next : Successors S P) (n : ℕ) (s : S) (b : Cash P) :
    (∀ p, finiteReserve next n s p ≤ b p) ↔
      ∀ t d, Within next n s t d → ∀ p, 0 ≤ b p - d p := by
  constructor
  · intro hb t d hp p
    have hd := (finiteReserve_le_iff next n s p (b p)).mp (hb p) t d hp
    linarith
  · intro hf p
    apply (finiteReserve_le_iff next n s p (b p)).mpr
    intro t d hp
    have h := hf t d hp p
    linarith

/-- Confirmed release to zero means every remaining prefix has nonpositive debit. -/
theorem finiteReserve_eq_zero_iff (next : Successors S P) (n : ℕ) (s : S) (p : P) :
    finiteReserve next n s p = 0 ↔ ∀ t d, Within next n s t d → d p ≤ 0 := by
  rw [← finiteReserve_le_iff]
  exact ⟨fun h => h.le, fun h => le_antisymm h (finiteReserve_nonneg next n s p)⟩

theorem Within.weaken {next : Successors S P} {n m : ℕ} {s t : S} {d : Cash P}
    (h : Within next n s t d) (hnm : n ≤ m) : Within next m s t d := by
  induction h generalizing m with
  | nil n s => exact .nil m s
  | @cons n s t u d c he hp ih =>
      cases m with
      | zero => omega
      | succ m => exact .cons he (ih (by omega))

theorem finiteReserve_mono_horizon (next : Successors S P) {n m : ℕ} (hnm : n ≤ m)
    (s : S) (p : P) : finiteReserve next n s p ≤ finiteReserve next m s p := by
  apply (finiteReserve_le_iff next n s p _).mpr
  intro t d hp
  exact (finiteReserve_le_iff next m s p _).mp le_rfl t d (hp.weaken hnm)

theorem Within.mono {next₁ next₂ : Successors S P}
    (hsub : ∀ s e, e ∈ next₁ s → e ∈ next₂ s)
    {n : ℕ} {s t : S} {d : Cash P} (hp : Within next₁ n s t d) :
    Within next₂ n s t d := by
  induction hp with
  | nil n s => exact .nil n s
  | @cons n s t u d c he hp ih => exact .cons (hsub s (t, d) he) ih

/-- Adding possible executions can only increase the cash requirement. -/
theorem finiteReserve_mono_successors {next₁ next₂ : Successors S P}
    (hsub : ∀ s e, e ∈ next₁ s → e ∈ next₂ s) (n : ℕ) (s : S) (p : P) :
    finiteReserve next₁ n s p ≤ finiteReserve next₂ n s p := by
  apply (finiteReserve_le_iff next₁ n s p _).mpr
  intro t d hp
  exact (finiteReserve_le_iff next₂ n s p _).mp le_rfl t d (hp.mono hsub)

/-- Order and duplication of declared outgoing edges are economically irrelevant. -/
theorem finiteReserve_eq_of_successors_equiv {next₁ next₂ : Successors S P}
    (heq : ∀ s e, e ∈ next₁ s ↔ e ∈ next₂ s) (n : ℕ) (s : S) (p : P) :
    finiteReserve next₁ n s p = finiteReserve next₂ n s p := by
  apply le_antisymm
  · exact finiteReserve_mono_successors (fun s e h => (heq s e).mp h) n s p
  · exact finiteReserve_mono_successors (fun s e h => (heq s e).mpr h) n s p

theorem Within.toCashPath {next : Successors S P} {n : ℕ} {s t : S} {d : Cash P}
    (hp : Within next n s t d) : CashPath (fun s d t => (t, d) ∈ next s) s t d := by
  induction hp with
  | nil n s => exact .nil s
  | cons he hp ih => exact .cons he ih

/-- Every nonnegative Bellman reserve dominates the exact requirement at every finite horizon. -/
theorem finiteReserve_le_reserve (next : Successors S P) (r : S → Cash P)
    (hr : Reserve (fun s d t => (t, d) ∈ next s) r) (n : ℕ) (s : S) (p : P) :
    finiteReserve next n s p ≤ r s p := by
  apply (finiteReserve_le_iff next n s p _).mpr
  intro t d hp
  have h := cashPath_reserve_bound hr hp.toCashPath p
  have hn := hr.nonneg t p
  linarith

/-- The existing least-fill reserve supplies the Bellman step inequality for every admissible
partial fill. `reserveOf_nonneg` supplies nonnegativity when the least-fill debits are nonnegative. -/
theorem fixed_lot_step (pre post : List WorkingOrder) (w : WorkingOrder) (m : ℕ)
    (posted : ℚ) (hm : m ≤ w.leastFills)
    (hposted : posted ≤ (m : ℚ) * w.leastFillDebit) :
    posted + reserveOf (reduced pre post w m) ≤ reserveOf (pre ++ w :: post) := by
  rw [reserveOf_reduced pre post w m hm]
  linarith

/-- A cumulative debit cap is also a potential, including when refunds make `paid' < paid`.
Subtract the *actual cumulative signed debit*, retaining the accumulator in the state. -/
theorem cumulative_cap_step (cap paid paid' : ℚ) (hpaid : paid ≤ cap)
    (hpaid' : paid' ≤ cap) :
    (paid' - paid) + max 0 (cap - paid') = max 0 (cap - paid) := by
  rw [max_eq_right (by linarith : 0 ≤ cap - paid'),
    max_eq_right (by linarith : 0 ≤ cap - paid)]
  ring

/-- A source-confirmed reduction of the cumulative cap releases only its decrease. Executed
but unposted principal and fees remain in `cap' - paid'`; a terminal status is not a payment. -/
theorem cumulative_cap_shrink_step (cap cap' paid paid' : ℚ)
    (hcap : cap' ≤ cap) (hpaid : paid ≤ cap) (hpaid' : paid' ≤ cap') :
    (paid' - paid) + max 0 (cap' - paid') ≤ max 0 (cap - paid) := by
  rw [max_eq_right (sub_nonneg.mpr hpaid'), max_eq_right (sub_nonneg.mpr hpaid)]
  linarith

/-- A fill transfers its incurred debit into the unposted obligation. Only actual cash posting
removes that obligation. The debit bound comes from the original posting law, including its
price-improvement and rounding conditions, rather than from the observed payment. -/
theorem fixed_lot_delayed_step (remaining filled : ℕ)
    (atomic pending incurred posted : ℚ) (hfill : filled ≤ remaining)
    (hincurred : incurred ≤ (filled : ℚ) * atomic) :
    posted + ((remaining - filled : ℕ) : ℚ) * atomic +
        (pending + incurred - posted) ≤ (remaining : ℚ) * atomic + pending := by
  rw [Nat.cast_sub hfill]
  nlinarith

/-- The keeper's actual rounded fill law discharges the incurred-debit premise. Existing
price-improvement lemmas may first bound a better-price fill by this limit-price debit. -/
theorem keeper_delayed_step (law : KeeperPostingLaw) (outlay price : ℚ)
    (remaining filled : ℕ) (pending posted : ℚ) (hfill : filled ≤ remaining) :
    posted + ((remaining - filled : ℕ) : ℚ) * law.atomicFillDebit outlay price +
        (pending + law.fillAlignedDebit outlay price ((filled : ℚ) * law.minFillQty) - posted) ≤
      (remaining : ℚ) * law.atomicFillDebit outlay price + pending :=
  fixed_lot_delayed_step remaining filled _ pending _ posted hfill
    (law.fillAlignedDebit_le_mul_atomic outlay price filled)

/-- Composition is coordinatewise in one pool and accounting unit. The same component list
must own both the actual debit and each reserve; this is not cross-currency netting. -/
theorem component_step {I : Type*} (components : List I) (before debit after : I → ℚ)
    (hstep : ∀ i ∈ components, debit i + after i ≤ before i) :
    (components.map debit).sum + (components.map after).sum ≤
      (components.map before).sum := by
  induction components with
  | nil => simp
  | cons i rest ih =>
    have hi := hstep i (List.mem_cons_self ..)
    have hr := ih (fun j hj => hstep j (List.mem_cons_of_mem i hj))
    simp only [List.map_cons, List.sum_cons]
    linarith

/-- Unchanged obligations cancel from the local transition inequality, however many unrelated
orders or positions exist. Their aggregate is retained, not recomputed from a smaller universe. -/
theorem frame_step (before debit after frame : ℚ) (hstep : debit + after ≤ before) :
    debit + (frame + after) ≤ frame + before := by linarith

/-- Source-derived cumulative posting caps supply a reserve on the original transition
relation. `hbound` concerns every source-admissible state, including every future posting prefix;
checking only observed payments does not establish it. `hposting` binds actual cash evolution,
and `hcap` permits a smaller cap only when the source continuation has genuinely contracted. -/
theorem reserve_of_cumulative_cap {edge : S → Cash P → S → Prop}
    (cap paid : S → Cash P) (hbound : ∀ s p, paid s p ≤ cap s p)
    (hposting : ∀ s d t, edge s d t → ∀ p, paid t p = paid s p + d p)
    (hcap : ∀ s d t, edge s d t → ∀ p, cap t p ≤ cap s p) :
    Reserve edge (fun s p => cap s p - paid s p) where
  nonneg := fun s p => sub_nonneg.mpr (hbound s p)
  step := by
    intro s d t he p
    have hp := hposting s d t he p
    have hc := hcap s d t he p
    linarith

/-- At the greatest affordable release, a worst remaining prefix leaves exactly zero cash. -/
theorem maximal_release (next : Successors S P) (n : ℕ) (s : S) (p : P)
    (cash released : ℚ) :
    (∀ t d, Within next n s t d → 0 ≤ cash - released - d p) ↔
      released ≤ cash - finiteReserve next n s p := by
  constructor
  · intro h
    obtain ⟨t, d, hp, hd⟩ := finiteReserve_attained next n s p
    have hnonneg := h t d hp
    rw [hd] at hnonneg
    linarith
  · intro h t d hp
    have hd := (finiteReserve_le_iff next n s p _).mp le_rfl t d hp
    linarith

/-! ## Maintenance margin and state-dependent collateral requirements -/

/-- A continuation reserve that also covers maintenance leaves the pool above its maintenance
requirement after every prefix. Cash solvency alone does not imply this stronger conclusion. -/
theorem cashPath_maintenance_funded {edge : S → Cash P → S → Prop} {r : S → Cash P}
    (hr : Reserve edge r) (maintenance : S → Cash P)
    (hm : ∀ s p, 0 ≤ maintenance s p) (hcover : ∀ s p, maintenance s p ≤ r s p)
    {s t : S} {d b : Cash P} (hcovered : ∀ p, r s p ≤ b p)
    (hpath : CashPath edge s t d) :
    ∀ p, maintenance t p ≤ b p - d p ∧ 0 ≤ b p - d p := by
  intro p
  have hcash := (cashPath_funded hr hcovered hpath p).1
  have hreq := le_trans (hcover t p) hcash
  exact ⟨hreq, le_trans (hm t p) hreq⟩

/-- Express the cash available above maintenance. A posting consumes its actual cash debit plus
the increase in maintenance. Falling requirements release capacity only in the state where they
fall; the original cash and maintenance remain separately represented. -/
def maintenanceAdjusted (next : Successors S P) (maintenance : S → Cash P) :
    Successors S P := fun s =>
  (next s).map fun e => (e.1, fun p => e.2 p + maintenance e.1 p - maintenance s p)

/-- Adjusting each posting changes the total debit by exactly the final minus initial
maintenance requirement, independently of intermediate changes. -/
theorem Within.adjust_maintenance {next : Successors S P} (maintenance : S → Cash P)
    {n : ℕ} {s t : S} {d : Cash P} (hp : Within next n s t d) :
    Within (maintenanceAdjusted next maintenance) n s t
      (fun p => d p + maintenance t p - maintenance s p) := by
  induction hp with
  | nil n s =>
      have hzero : (fun p => (0 : ℚ) + maintenance s p - maintenance s p) =
          (fun _ => 0) := by funext p; ring
      rw [hzero]
      exact .nil n s
  | @cons n s t u d c he hp ih =>
      have he' : (t, fun p => d p + maintenance t p - maintenance s p) ∈
          maintenanceAdjusted next maintenance s :=
        List.mem_map.mpr ⟨(t, d), he, rfl⟩
      have hpath := Within.cons he' ih
      convert hpath using 1; (funext p; ring)

/-- The adjusted transition tree has no extra paths: every adjusted prefix comes from an
original cash prefix with the telescoping maintenance difference. -/
theorem Within.of_adjusted_maintenance {next : Successors S P} (maintenance : S → Cash P)
    {n : ℕ} {s t : S} {d : Cash P}
    (hp : Within (maintenanceAdjusted next maintenance) n s t d) :
    ∃ c, Within next n s t c ∧ ∀ p, d p = c p + maintenance t p - maintenance s p := by
  induction hp with
  | nil n s =>
      refine ⟨fun _ => 0, .nil n s, ?_⟩
      intro p
      ring
  | @cons n s t u d c he hp ih =>
      obtain ⟨⟨v, debit⟩, hmem, heq⟩ := List.mem_map.mp he
      have hv : v = t := congrArg Prod.fst heq
      subst v
      have hd : (fun p => debit p + maintenance t p - maintenance s p) = d :=
        congrArg Prod.snd heq
      obtain ⟨rest, hrest, htotal⟩ := ih
      refine ⟨fun p => debit p + rest p, .cons hmem hrest, ?_⟩
      intro p
      have hdp := congrFun hd p
      have hcp := htotal p
      dsimp only at hdp ⊢
      linarith

/-- Exact cash needed for all prefix maintenance obligations, obtained from the already proved
cash-reserve calculus. At horizon zero the current maintenance is still owed. -/
def finiteMaintenanceReserve (next : Successors S P) (maintenance : S → Cash P)
    (n : ℕ) (s : S) (p : P) : ℚ :=
  maintenance s p + finiteReserve (maintenanceAdjusted next maintenance) n s p

theorem finiteMaintenanceReserve_zero (next : Successors S P) (maintenance : S → Cash P)
    (s : S) (p : P) : finiteMaintenanceReserve next maintenance 0 s p = maintenance s p := by
  simp [finiteMaintenanceReserve, finiteReserve]

/-- Least sufficiency for maintenance: initial cash covers the reserve exactly when it covers
the actual cumulative cash debit plus the maintenance due at every reachable prefix. -/
theorem finiteMaintenanceReserve_le_iff (next : Successors S P) (maintenance : S → Cash P)
    (n : ℕ) (s : S) (p : P) (b : ℚ) :
    finiteMaintenanceReserve next maintenance n s p ≤ b ↔
      ∀ t d, Within next n s t d → d p + maintenance t p ≤ b := by
  constructor
  · intro hb t d hp
    have hbound : finiteReserve (maintenanceAdjusted next maintenance) n s p ≤
        b - maintenance s p := by
      unfold finiteMaintenanceReserve at hb
      linarith
    have hd := (finiteReserve_le_iff (maintenanceAdjusted next maintenance) n s p
      (b - maintenance s p)).mp hbound t _ (hp.adjust_maintenance maintenance)
    linarith
  · intro h
    have hbound : finiteReserve (maintenanceAdjusted next maintenance) n s p ≤
        b - maintenance s p := by
      apply (finiteReserve_le_iff (maintenanceAdjusted next maintenance) n s p _).mpr
      intro t d hp
      obtain ⟨c, hc, heq⟩ := hp.of_adjusted_maintenance maintenance
      have hcash := h t c hc
      have htotal := heq p
      linarith
    unfold finiteMaintenanceReserve
    linarith

/-- A finite prefix attains each pool's largest cumulative debit plus required maintenance. -/
theorem finiteMaintenanceReserve_attained (next : Successors S P)
    (maintenance : S → Cash P) (n : ℕ) (s : S) (p : P) :
    ∃ t d, Within next n s t d ∧
      d p + maintenance t p = finiteMaintenanceReserve next maintenance n s p := by
  obtain ⟨t, d, hp, heq⟩ := finiteReserve_attained
    (maintenanceAdjusted next maintenance) n s p
  obtain ⟨c, hc, htotal⟩ := hp.of_adjusted_maintenance maintenance
  refine ⟨t, c, hc, ?_⟩
  have ht := htotal p
  unfold finiteMaintenanceReserve
  linarith

theorem current_maintenance_le_finiteReserve (next : Successors S P)
    (maintenance : S → Cash P) (n : ℕ) (s : S) (p : P) :
    maintenance s p ≤ finiteMaintenanceReserve next maintenance n s p := by
  have h := finiteReserve_nonneg (maintenanceAdjusted next maintenance) n s p
  unfold finiteMaintenanceReserve
  linarith

theorem finiteMaintenanceReserve_nonneg (next : Successors S P) (maintenance : S → Cash P)
    (hm : ∀ s p, 0 ≤ maintenance s p) (n : ℕ) (s : S) (p : P) :
    0 ≤ finiteMaintenanceReserve next maintenance n s p :=
  le_trans (hm s p) (current_maintenance_le_finiteReserve next maintenance n s p)

/-- The familiar Bellman recurrence follows from the path characterization. The outer `max`
retains maintenance due *now* even if every possible later posting is a credit. -/
theorem finiteMaintenanceReserve_succ (next : Successors S P) (maintenance : S → Cash P)
    (hm : ∀ s p, 0 ≤ maintenance s p) (n : ℕ) (s : S) (p : P) :
    finiteMaintenanceReserve next maintenance (n + 1) s p =
      max (maintenance s p)
        (peak ((next s).map fun e => e.2 p + finiteMaintenanceReserve next maintenance n e.1 p)) := by
  apply le_antisymm
  · apply (finiteMaintenanceReserve_le_iff next maintenance (n + 1) s p _).mpr
    intro t d hp
    cases hp with
    | nil => simp
    | @cons _ _ v _ debit rest he hrest =>
        have htail := (finiteMaintenanceReserve_le_iff next maintenance n v p _).mp le_rfl _ _ hrest
        have hedge : debit p + finiteMaintenanceReserve next maintenance n v p ≤
            peak ((next s).map fun e => e.2 p + finiteMaintenanceReserve next maintenance n e.1 p) :=
          le_peak_of_mem (List.mem_map.mpr ⟨(v, debit), he, rfl⟩)
        have hmax := le_max_right (maintenance s p)
          (peak ((next s).map fun e => e.2 p + finiteMaintenanceReserve next maintenance n e.1 p))
        dsimp only
        linarith
  · apply max_le
    · exact current_maintenance_le_finiteReserve next maintenance (n + 1) s p
    · apply (peak_le_iff _ _).mpr
      refine ⟨finiteMaintenanceReserve_nonneg next maintenance hm (n + 1) s p, ?_⟩
      intro x hx
      obtain ⟨⟨t, debit⟩, he, rfl⟩ := List.mem_map.mp hx
      obtain ⟨u, d, hp, hd⟩ := finiteMaintenanceReserve_attained next maintenance n t p
      have hb := (finiteMaintenanceReserve_le_iff next maintenance (n + 1) s p _).mp
        le_rfl u _ (Within.cons he hp)
      dsimp only at hb ⊢
      linarith

theorem finiteMaintenanceReserve_insufficient (next : Successors S P)
    (maintenance : S → Cash P) (n : ℕ) (s : S) (p : P) (b : ℚ)
    (hb : b < finiteMaintenanceReserve next maintenance n s p) :
    ∃ t d, Within next n s t d ∧ b - d p < maintenance t p := by
  obtain ⟨t, d, hp, hd⟩ := finiteMaintenanceReserve_attained next maintenance n s p
  exact ⟨t, d, hp, by linarith⟩

/-- A release is affordable exactly when every subsequent prefix remains above maintenance. -/
theorem maximal_maintenance_release (next : Successors S P) (maintenance : S → Cash P)
    (n : ℕ) (s : S) (p : P) (cash released : ℚ) :
    (∀ t d, Within next n s t d → maintenance t p ≤ cash - released - d p) ↔
      released ≤ cash - finiteMaintenanceReserve next maintenance n s p := by
  constructor
  · intro h
    obtain ⟨t, d, hp, hd⟩ := finiteMaintenanceReserve_attained next maintenance n s p
    have hfunded := h t d hp
    linarith
  · intro h t d hp
    have hd := (finiteMaintenanceReserve_le_iff next maintenance n s p _).mp le_rfl t d hp
    linarith

/-! ## Exact controls: credit ordering, late fills, and segregated accounts -/

/-- A five-unit debit can still post after a terminal notification; `false` means it is accounted. -/
def lateFill : Successors Bool Unit := fun terminalSeen =>
  if terminalSeen then [(false, fun _ => 5)] else []

theorem terminal_notification_reserve : finiteReserve lateFill 1 true () = 5 := by
  norm_num [finiteReserve, lateFill, peak]

theorem accounted_fill_reserve : finiteReserve lateFill 1 false () = 0 := by
  norm_num [finiteReserve, lateFill, peak]

theorem releasing_before_late_fill_is_insolvent :
    ∃ t d, Within lateFill 1 true t d ∧ (5 : ℚ) - 4 - d () < 0 := by
  apply finiteReserve_insufficient lateFill 1 true () (5 - 4)
  rw [terminal_notification_reserve]
  norm_num

/-- A credit received before a later debit can fund it; the reverse order needs ten units. -/
def creditFirst : Successors (Fin 3) Unit := fun s =>
  if s = 0 then [(1, fun _ => -7)] else if s = 1 then [(2, fun _ => 10)] else []

def debitFirst : Successors (Fin 3) Unit := fun s =>
  if s = 0 then [(1, fun _ => 10)] else if s = 1 then [(2, fun _ => -7)] else []

theorem posting_order_changes_required_cash :
    finiteReserve creditFirst 2 0 () = 3 ∧ finiteReserve debitFirst 2 0 () = 10 := by
  norm_num [finiteReserve, creditFirst, debitFirst, peak]

/-- Positive total cash is consistent with insolvency in one segregated pool. -/
theorem aggregate_cash_does_not_fund_segregated_pools :
    let next : Successors Unit Bool := fun _ => [((), fun p => if p then 0 else 1)]
    let b : Cash Bool := fun p => if p then 10 else 0
    0 ≤ b true + b false - 1 ∧ ¬ (∀ p, finiteReserve next 1 () p ≤ b p) := by
  dsimp only
  constructor
  · norm_num
  · intro h
    have hf := h false
    norm_num [finiteReserve, peak] at hf

/-- Maintenance can rise without a cash posting. -/
def marginCall : Successors Bool Unit := fun initial =>
  if initial then [(false, fun _ => 0)] else []

def requiredMaintenance : Bool → Cash Unit := fun initial _ => if initial then 2 else 7

theorem maintenance_can_exceed_cash_reserve :
    finiteReserve marginCall 1 true () = 0 ∧
      finiteMaintenanceReserve marginCall requiredMaintenance 1 true () = 7 := by
  norm_num [finiteReserve, finiteMaintenanceReserve, maintenanceAdjusted,
    marginCall, requiredMaintenance, peak]

/-- Three units of cash survive every posting, but fail the seven-unit maintenance call. -/
theorem positive_cash_can_fail_maintenance :
    (∀ t d, Within marginCall 1 true t d → 0 ≤ (3 : ℚ) - d ()) ∧
      ∃ t d, Within marginCall 1 true t d ∧ (3 : ℚ) - d () < requiredMaintenance t () := by
  constructor
  · intro t d hp
    have hbound : finiteReserve marginCall 1 true () ≤ 3 := by
      rw [maintenance_can_exceed_cash_reserve.1]
      norm_num
    have hd := (finiteReserve_le_iff marginCall 1 true () 3).mp hbound t d hp
    linarith
  · apply finiteMaintenanceReserve_insufficient marginCall requiredMaintenance 1 true () 3
    rw [maintenance_can_exceed_cash_reserve.2]
    norm_num

end SemArb.World.ContinuationReserve
