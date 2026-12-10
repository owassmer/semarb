import SemArb.World.Statement

/-!
# Conditioning a credal family

`DiscreteLaw` is the canonical rational law already used by the desk's trajectory certificates.
These results supply the missing step between an unconditional calibration neighbourhood and a
decision after an observed event. A positive event mass at an anchor alone does not establish
that every law in its neighbourhood can be conditioned. An event-mass floor strictly exceeding
the TV radius does. Conditioning can enlarge the radius; it never removes a structurally
admissible world from the separate hard-solvency obligation.

No independence or product-support assumption enters these results.
-/

set_option autoImplicit false

namespace SemArb.World.CredalConditioning

open scoped BigOperators

variable {n : ℕ}

def eventMass (p : DiscreteLaw n) (event : Fin n → Bool) : ℚ :=
  ∑ i, if event i then p.prob i else 0

theorem eventMass_nonneg (p : DiscreteLaw n) (event : Fin n → Bool) :
    0 ≤ eventMass p event := by
  apply Finset.sum_nonneg
  intro i _
  split <;> simp_all [p.nonneg]

theorem eventMass_complement (p : DiscreteLaw n) (event : Fin n → Bool) :
    eventMass p event + eventMass p (fun i => !(event i)) = 1 := by
  rw [eventMass, eventMass, ← Finset.sum_add_distrib, ← p.sum_one]
  apply Finset.sum_congr rfl
  intro i _
  cases event i <;> simp

theorem eventMass_eq_expect (p : DiscreteLaw n) (event : Fin n → Bool) :
    eventMass p event = p.expect (fun i => if event i then 1 else 0) := by
  unfold eventMass DiscreteLaw.expect
  apply Finset.sum_congr rfl
  intro i _
  cases he : event i <;> simp [he]

theorem eventMass_difference_le_tv (p q : DiscreteLaw n) (event : Fin n → Bool) :
    |eventMass p event - eventMass q event| ≤ p.tv q := by
  rw [eventMass_eq_expect, eventMass_eq_expect]
  have h := tv_expect_bound p q (fun i => if event i then 1 else 0) 0 1
    (fun i => by cases event i <;> norm_num)
  simpa using h

theorem event_support_of_radius (p q : DiscreteLaw n) (event : Fin n → Bool)
    (massFloor radius : ℚ) (hfloor : massFloor ≤ eventMass q event)
    (hradius : p.tv q ≤ radius) (hgap : radius < massFloor) :
    0 < eventMass p event ∧ massFloor - radius ≤ eventMass p event := by
  have h := (abs_le.mp (eventMass_difference_le_tv p q event)).1
  constructor <;> linarith

def conditioned (p : DiscreteLaw n) (event : Fin n → Bool)
    (hpos : 0 < eventMass p event) : DiscreteLaw n where
  prob := fun i => (if event i then p.prob i else 0) / eventMass p event
  nonneg := fun i => div_nonneg (by cases event i <;> simp [p.nonneg]) (le_of_lt hpos)
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hpos)

theorem conditioned_expect (p : DiscreteLaw n) (event : Fin n → Bool)
    (hpos : 0 < eventMass p event) (f : Fin n → ℚ) :
    (conditioned p event hpos).expect f =
      (∑ i, if event i then p.prob i * f i else 0) / eventMass p event := by
  unfold DiscreteLaw.expect conditioned
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  cases he : event i <;> simp [he, div_mul_eq_mul_div]

def restrictedDistance (p q : DiscreteLaw n) (event : Fin n → Bool) : ℚ :=
  ∑ i, if event i then |p.prob i - q.prob i| else 0

theorem tv_symmetry (p q : DiscreteLaw n) : p.tv q = q.tv p := by
  unfold DiscreteLaw.tv
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact abs_sub_comm _ _

theorem event_difference_le_restricted (p q : DiscreteLaw n) (event : Fin n → Bool) :
    |eventMass p event - eventMass q event| ≤ restrictedDistance p q event := by
  have heq : eventMass p event - eventMass q event =
      ∑ i, if event i then p.prob i - q.prob i else 0 := by
    unfold eventMass
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases event i <;> simp
  rw [heq]
  calc
    _ ≤ ∑ i, |if event i then p.prob i - q.prob i else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = restrictedDistance p q event := by
      apply Finset.sum_congr rfl
      intro i _
      cases event i <;> simp

/-- Mass displaced out of the event also consumes the original total-variation budget. -/
theorem restricted_plus_mass_difference_le (p q : DiscreteLaw n) (event : Fin n → Bool) :
    restrictedDistance p q event + |eventMass p event - eventMass q event| ≤
      2 * p.tv q := by
  have heq : restrictedDistance p q event +
      restrictedDistance p q (fun i => !(event i)) = 2 * p.tv q := by
    unfold restrictedDistance DiscreteLaw.tv
    rw [← Finset.sum_add_distrib]
    have hpoint : (∑ i, ((if event i then |p.prob i - q.prob i| else 0) +
        (if !(event i) then |p.prob i - q.prob i| else 0))) =
        ∑ i, |p.prob i - q.prob i| := by
      apply Finset.sum_congr rfl
      intro i _
      cases event i <;> simp
    rw [hpoint]
    ring
  have hcomp := event_difference_le_restricted p q (fun i => !(event i))
  have hp := eventMass_complement p event
  have hq := eventMass_complement q event
  have habs : |eventMass p (fun i => !(event i)) - eventMass q (fun i => !(event i))| =
      |eventMass p event - eventMass q event| := by
    have hid : eventMass p (fun i => !(event i)) - eventMass q (fun i => !(event i)) =
        -(eventMass p event - eventMass q event) := by linarith
    rw [hid, abs_neg]
  rw [habs] at hcomp
  linarith

/-- Sharp universal radius amplification: `TV(p(.|A),q(.|A)) ≤ TV(p,q)/p(A)`.
Swapping the laws also gives the bound with denominator `q(A)`. -/
theorem conditioned_tv_le (p q : DiscreteLaw n) (event : Fin n → Bool)
    (hp : 0 < eventMass p event) (hq : 0 < eventMass q event) :
    (conditioned p event hp).tv (conditioned q event hq) ≤
      p.tv q / eventMass p event := by
  let P := eventMass p event
  let Q := eventMass q event
  have hP : 0 < P := hp
  have hQ : 0 < Q := hq
  have hpoint : ∀ i, |(if event i then p.prob i else 0) / P -
      (if event i then q.prob i else 0) / Q| ≤
      (if event i then |p.prob i - q.prob i| else 0) / P +
      ((if event i then q.prob i else 0) / Q) * (|P - Q| / P) := by
    intro i
    cases he : event i
    · simp
    · simp only [ite_true]
      have hid : p.prob i / P - q.prob i / Q =
          (p.prob i - q.prob i) / P + (q.prob i / Q) * ((Q - P) / P) := by
        field_simp
        ring
      rw [hid]
      calc
        _ ≤ |(p.prob i - q.prob i) / P| + |(q.prob i / Q) * ((Q - P) / P)| :=
          abs_add_le _ _
        _ = |p.prob i - q.prob i| / P + (q.prob i / Q) * (|P - Q| / P) := by
          rw [abs_div, abs_of_pos hP, abs_mul,
            abs_of_nonneg (div_nonneg (q.nonneg i) (le_of_lt hQ)), abs_div,
            abs_of_pos hP, abs_sub_comm Q P]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpoint i)
  have hqnorm : (∑ i, (if event i then q.prob i else 0) / Q) = 1 := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hQ)
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, hqnorm, one_mul] at hsum
  have htotal := restricted_plus_mass_difference_le p q event
  change restrictedDistance p q event + |P - Q| ≤ 2 * p.tv q at htotal
  have hscaled := (div_le_div_of_nonneg_right htotal (le_of_lt hP))
  change (1 / 2 : ℚ) * (∑ i, |(if event i then p.prob i else 0) / P -
    (if event i then q.prob i else 0) / Q|) ≤ p.tv q / P
  change (∑ i, |(if event i then p.prob i else 0) / P -
    (if event i then q.prob i else 0) / Q|) ≤
    restrictedDistance p q event / P + |P - Q| / P at hsum
  rw [add_div, mul_div_assoc] at hscaled
  linarith

/-- A prior ball with `radius < massFloor` yields a defined posterior ball with a computed radius. -/
theorem conditioned_ball_bound (p q : DiscreteLaw n) (event : Fin n → Bool)
    (massFloor radius : ℚ) (hfloor : massFloor ≤ eventMass q event)
    (hradius : p.tv q ≤ radius) (hgap : radius < massFloor) :
    ∃ (hp : 0 < eventMass p event) (hq : 0 < eventMass q event),
      (conditioned p event hp).tv (conditioned q event hq) ≤ radius / massFloor := by
  have hrad : 0 ≤ radius := le_trans (p.tv_nonneg q) hradius
  obtain ⟨hp, _⟩ := event_support_of_radius p q event massFloor radius hfloor hradius hgap
  have hq : 0 < eventMass q event := by linarith
  have hswap := conditioned_tv_le q p event hq hp
  rw [tv_symmetry (conditioned q event hq), tv_symmetry q p] at hswap
  refine ⟨hp, hq, le_trans hswap ?_⟩
  calc
    p.tv q / eventMass q event ≤ radius / eventMass q event :=
      div_le_div_of_nonneg_right hradius (le_of_lt hq)
    _ ≤ radius / massFloor :=
      div_le_div_of_nonneg_left hrad (by linarith) hfloor

/-- The strict event-mass margin is substantive: a neighbouring law can give the event no mass. -/
theorem positive_anchor_can_have_zero_mass_neighbour :
    let q : DiscreteLaw 2 := ⟨fun _ => 1 / 2, fun _ => by norm_num, by simp⟩
    let p : DiscreteLaw 2 := ⟨fun i => if i = 0 then 0 else 1,
      fun i => by split <;> norm_num, by simp [Fin.sum_univ_two]⟩
    let event : Fin 2 → Bool := fun i => i == 0
    eventMass q event = 1 / 2 ∧ p.tv q = 1 / 2 ∧ eventMass p event = 0 := by
  norm_num [eventMass, DiscreteLaw.tv, Fin.sum_univ_two]

end SemArb.World.CredalConditioning
