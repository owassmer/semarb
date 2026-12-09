import SemArb.World.Query

/-!
# Funding with reserves: every working order of a pool at once

`linear_fee_contract_funded` funds one cash-secured order. A pool carries many working orders at
once, and any of them may fill, in part, at any moment. Each fill of an order posts at most its
number of least fills times what one least fill posts at the order's limit
(`KeeperPostingLaw.fillAlignedDebit_le_mul_atomic`, with `partition_debit_sum_le` over the ways the
order can fill). So reserving, for every working order, its remaining least fills times one least
fill's debit, and admitting a new order only where the pool's buying power covers every reserve and
its own, keeps the pool's buying power from going below zero at every reachable prefix: across any
interleaving of partial fills, cancels and settlements.

This is the law `exact::funding` realizes: `funded` admits an act where the base, less every reserve,
less the act's own worst debit, is not negative.
-/

set_option autoImplicit false

namespace SemArb
namespace World

/-- A working order of the pool: how many least fills of it can still fill, and the most one least
fill of it posts (`KeeperPostingLaw.atomicFillDebit` at its limit). -/
structure WorkingOrder where
  leastFills : ℕ
  leastFillDebit : ℚ

/-- What one working order holds back: its remaining least fills times one least fill's debit. -/
def WorkingOrder.reserve (w : WorkingOrder) : ℚ :=
  (w.leastFills : ℚ) * w.leastFillDebit

/-- A pool's buying power and its working orders. -/
structure ReservedPool where
  power : ℚ
  working : List WorkingOrder

/-- Every working order's reserve, summed. -/
def reserveOf (working : List WorkingOrder) : ℚ :=
  (working.map WorkingOrder.reserve).sum

/-- The working orders with one of them reduced by `m` least fills. -/
def reduced (pre post : List WorkingOrder) (w : WorkingOrder) (m : ℕ) : List WorkingOrder :=
  pre ++ { w with leastFills := w.leastFills - m } :: post

/-- What the world may do to a pool: fill `m` least fills of a working order, posting at most `m`
times one least fill's debit; cancel some of a working order; or credit a settlement that is not
negative. -/
def reservedWorldStep (s₁ s₂ : ReservedPool) : Prop :=
  (∃ (pre post : List WorkingOrder) (w : WorkingOrder) (m : ℕ) (posted : ℚ),
      s₁.working = pre ++ w :: post ∧ m ≤ w.leastFills ∧
      posted ≤ (m : ℚ) * w.leastFillDebit ∧
      s₂ = { power := s₁.power - posted, working := reduced pre post w m }) ∨
  (∃ (pre post : List WorkingOrder) (w : WorkingOrder) (m : ℕ),
      s₁.working = pre ++ w :: post ∧ m ≤ w.leastFills ∧
      s₂ = { power := s₁.power, working := reduced pre post w m }) ∨
  (∃ credit : ℚ, 0 ≤ credit ∧ s₂ = { power := s₁.power + credit, working := s₁.working })

/-- What the desk may do: open an order only where the pool's buying power covers every reserve and
the new order's own; or cancel some of a working order. -/
def reservedDeskStep (s₁ s₂ : ReservedPool) : Prop :=
  (∃ w : WorkingOrder, 0 ≤ w.leastFillDebit ∧
      reserveOf s₁.working + w.reserve ≤ s₁.power ∧
      s₂ = { power := s₁.power, working := w :: s₁.working }) ∨
  (∃ (pre post : List WorkingOrder) (w : WorkingOrder) (m : ℕ),
      s₁.working = pre ++ w :: post ∧ m ≤ w.leastFills ∧
      s₂ = { power := s₁.power, working := reduced pre post w m })

/-- The economic system of one pool whose orders are funded by their reserves. -/
def reservedSystem (viewOf : ReservedPool → View) (pool : Name .agreement) :
    EconomicSystem ReservedPool where
  viewOf := viewOf
  pools := [pool]
  deskStep := fun _ => reservedDeskStep
  worldStep := reservedWorldStep
  maintenanceShortfall := fun s _ => -s.power
  poolEquity := fun s _ => s.power

/-- The reserves of a list split around one order are the parts' reserves. -/
theorem reserveOf_split (pre post : List WorkingOrder) (w : WorkingOrder) :
    reserveOf (pre ++ w :: post) = reserveOf pre + w.reserve + reserveOf post := by
  unfold reserveOf
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  ring

/-- Reducing an order by `m ≤` its least fills lowers the reserves by `m` least fills' debit. -/
theorem reserveOf_reduced (pre post : List WorkingOrder) (w : WorkingOrder) (m : ℕ)
    (hm : m ≤ w.leastFills) :
    reserveOf (reduced pre post w m) =
      reserveOf (pre ++ w :: post) - (m : ℚ) * w.leastFillDebit := by
  unfold reduced
  rw [reserveOf_split, reserveOf_split]
  unfold WorkingOrder.reserve
  simp only
  rw [Nat.cast_sub hm]
  ring

/-- Reserves of orders whose least fills post nothing negative are not negative. -/
theorem reserveOf_nonneg (working : List WorkingOrder)
    (h : ∀ w ∈ working, 0 ≤ w.leastFillDebit) : 0 ≤ reserveOf working := by
  unfold reserveOf
  apply List.sum_nonneg
  intro x hx
  rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
  exact mul_nonneg (Nat.cast_nonneg _) (h w hw)

/-- **Funding with reserves (`reserves_funded`).** Where every working order's least fill posts
nothing negative and the pool's buying power covers every reserve, the pool stays funded at every
reachable prefix: no interleaving of partial fills, cancels, settlements, and orders the desk opens
only where they are covered takes its buying power below zero. -/
theorem reserves_funded (viewOf : ReservedPool → View) (pool : Name .agreement) (policy : Policy)
    (start : ReservedPool)
    (hdebits : ∀ w ∈ start.working, 0 ≤ w.leastFillDebit)
    (hcovered : reserveOf start.working ≤ start.power) :
    Funded (reservedSystem viewOf pool) policy start := by
  let Inv : ReservedPool → Prop := fun s =>
    (∀ w ∈ s.working, 0 ≤ w.leastFillDebit) ∧ reserveOf s.working ≤ s.power
  -- A reduced list keeps every order's least-fill debit.
  have hkeep : ∀ (pre post : List WorkingOrder) (w : WorkingOrder) (m : ℕ),
      (∀ x ∈ pre ++ w :: post, 0 ≤ x.leastFillDebit) →
      ∀ x ∈ reduced pre post w m, 0 ≤ x.leastFillDebit := by
    intro pre post w m h x hx
    unfold reduced at hx
    rcases List.mem_append.mp hx with hpre | hrest
    · exact h x (List.mem_append_left _ hpre)
    · rcases List.mem_cons.mp hrest with rfl | hpost
      · exact h w (List.mem_append_right _ (List.mem_cons_self ..))
      · exact h x (List.mem_append_right _ (List.mem_cons_of_mem _ hpost))
  apply funded_of_reaches (reservedSystem viewOf pool) policy start Inv
  · exact ⟨hdebits, hcovered⟩
  · intro x y hdesk ⟨hnn, hcov⟩
    rcases hdesk with ⟨w, hw, hroom, rfl⟩ | ⟨pre, post, w, m, hsplit, hm, rfl⟩
    · refine ⟨?_, ?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hw
        · exact hnn v hv
      · show reserveOf (w :: x.working) ≤ x.power
        unfold reserveOf
        simp only [List.map_cons, List.sum_cons]
        unfold reserveOf at hroom
        linarith
    · rw [hsplit] at hnn hcov
      refine ⟨hkeep pre post w m hnn, ?_⟩
      show reserveOf (reduced pre post w m) ≤ x.power
      rw [reserveOf_reduced pre post w m hm]
      have hd : 0 ≤ w.leastFillDebit := hnn w (List.mem_append_right _ (List.mem_cons_self ..))
      have : 0 ≤ (m : ℚ) * w.leastFillDebit := mul_nonneg (Nat.cast_nonneg _) hd
      linarith
  · intro x y hworld ⟨hnn, hcov⟩
    rcases hworld with
      ⟨pre, post, w, m, posted, hsplit, hm, hposted, rfl⟩ |
      ⟨pre, post, w, m, hsplit, hm, rfl⟩ |
      ⟨credit, hcredit, rfl⟩
    · rw [hsplit] at hnn hcov
      refine ⟨hkeep pre post w m hnn, ?_⟩
      show reserveOf (reduced pre post w m) ≤ x.power - posted
      rw [reserveOf_reduced pre post w m hm]
      linarith
    · rw [hsplit] at hnn hcov
      refine ⟨hkeep pre post w m hnn, ?_⟩
      show reserveOf (reduced pre post w m) ≤ x.power
      rw [reserveOf_reduced pre post w m hm]
      have hd : 0 ≤ w.leastFillDebit := hnn w (List.mem_append_right _ (List.mem_cons_self ..))
      have : 0 ≤ (m : ℚ) * w.leastFillDebit := mul_nonneg (Nat.cast_nonneg _) hd
      linarith
    · exact ⟨hnn, by show reserveOf x.working ≤ x.power + credit; linarith⟩
  · intro x ⟨hnn, hcov⟩ p _
    show -x.power ≤ 0
    have := reserveOf_nonneg x.working hnn
    linarith

end World
end SemArb
