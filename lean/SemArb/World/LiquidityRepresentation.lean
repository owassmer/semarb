import SemArb.World.Schema
import SemArb.World.LinearCertificates

/-!
# Executable resources and their quote representations

Different quotations can consume the same executable resource. Their displayed quantities need
not use the same units. `Representation` records the resource identity and the positive conversion
from quote units to resource units; `aggregate` adds the uses of each resource before applying its
one capacity. Neither identity nor the conversion follows from complementary terminal payoffs.

Cash is a vector, with a separate coordinate for every native account/asset and execution prefix.
The finite-sum change of coordinates preserves that entire vector when each quote's cash amounts
convert to the declared resource amounts. This local condition includes acquisition cost, fees,
collateral movements and intermediate postings, not just final payoff. Shared capacity alone
does not imply it: quotations with different route economics retain separate decision coordinates
even when their resource uses must be added together.

A representative section reconstructs each resource allocation in one selected quotation.
`SectionExecution` states the additional source-licensed route, quantity-granularity and joint
execution premises needed to replace alternatives. The cash, capacity and objective identities
are derived; they are not fields of that contract. The objective theorem applies to objectives
of the preserved cash vector. Extra observations, such as route-dependent latency, need their
own preservation result before an objective using them can be transported.

These are results about a declared finite resource model. They neither establish a publisher's
resource identity from a citation nor refine `VenueEntry`, the Rust book fold, or its collectors.
-/

set_option autoImplicit false

namespace SemArb.World.LiquidityRepresentation

open scoped BigOperators

/-- Native balances at different execution prefixes remain different coordinates. The prefix
type may include the execution scenario as well as its place in the path. -/
structure CashCoordinate (Prefix : Type*) where
  account : Name .agreement
  asset : Name .asset
  executionPrefix : Prefix

/-- A source-declared shared execution identity and change of quantity units. This says nothing
about a route's legal permission, fee schedule, or the equality of its cash consequences. -/
structure Representation (Quote Resource : Type*) where
  resource : Quote → Resource
  units : Quote → ℚ
  units_pos : ∀ q, 0 < units q

variable {Quote Resource Coordinate : Type*}

/-- Uses of one physical resource, measured in that resource's units. -/
def aggregate [Fintype Quote] [DecidableEq Resource]
    (m : Representation Quote Resource) (x : Quote → ℚ) (r : Resource) : ℚ :=
  ∑ q, if m.resource q = r then m.units q * x q else 0

/-- Cash is added only within the same native coordinate. -/
def cash [Fintype Quote] (amounts : Quote → Coordinate → ℚ)
    (x : Quote → ℚ) (c : Coordinate) : ℚ :=
  ∑ q, x q * amounts q c

/-- The per-quote amounts implied by a change of units in a declared resource cash vector. -/
def quotedAmounts (m : Representation Quote Resource)
    (amounts : Resource → Coordinate → ℚ) (q : Quote) (c : Coordinate) : ℚ :=
  m.units q * amounts (m.resource q) c

section Aggregation

variable [Fintype Quote] [Fintype Resource] [DecidableEq Resource]

omit [Fintype Resource] in
theorem aggregate_nonnegative (m : Representation Quote Resource) (x : Quote → ℚ)
    (hx : ∀ q, 0 ≤ x q) (r : Resource) : 0 ≤ aggregate m x r := by
  apply Finset.sum_nonneg
  intro q _
  split_ifs
  · exact mul_nonneg (le_of_lt (m.units_pos q)) (hx q)
  · exact le_rfl

/-- Distributivity and summation over resource fibres give the complete change-of-units law. -/
theorem cash_aggregate (m : Representation Quote Resource)
    (amounts : Resource → Coordinate → ℚ) (x : Quote → ℚ) :
    cash (quotedAmounts m amounts) x = cash amounts (aggregate m x) := by
  funext c
  unfold cash aggregate quotedAmounts
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  simp only [ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- Actual quote amounts can be normalized only after their *local* unit-conversion law has
been established. A shared order identifier or equal terminal payoff does not supply this law. -/
theorem cash_aggregate_of_unit_conversion (m : Representation Quote Resource)
    (quoteAmounts : Quote → Coordinate → ℚ) (resourceAmounts : Resource → Coordinate → ℚ)
    (hunits : ∀ q c, quoteAmounts q c = m.units q * resourceAmounts (m.resource q) c)
    (x : Quote → ℚ) :
    cash quoteAmounts x = cash resourceAmounts (aggregate m x) := by
  have h : quoteAmounts = quotedAmounts m resourceAmounts := by
    funext q c
    exact hunits q c
  rw [h]
  exact cash_aggregate m resourceAmounts x

/-- Initial cash and required maintenance are stated independently in every native prefix
coordinate. A terminal balance is not substituted for the intermediate requirements. -/
def PrefixSolvent (opening maintenance flow : Coordinate → ℚ) : Prop :=
  ∀ c, 0 ≤ maintenance c ∧ maintenance c ≤ opening c + flow c

theorem aggregation_preserves_prefix_solvency (m : Representation Quote Resource)
    (quoteAmounts : Quote → Coordinate → ℚ) (resourceAmounts : Resource → Coordinate → ℚ)
    (hunits : ∀ q c, quoteAmounts q c = m.units q * resourceAmounts (m.resource q) c)
    (opening maintenance : Coordinate → ℚ) (x : Quote → ℚ) :
    PrefixSolvent opening maintenance (cash quoteAmounts x) ↔
      PrefixSolvent opening maintenance (cash resourceAmounts (aggregate m x)) := by
  rw [cash_aggregate_of_unit_conversion m quoteAmounts resourceAmounts hunits x]

/-- Nonnegative quote uses must fit the shared capacity after conversion and aggregation. -/
def WithinCapacity (m : Representation Quote Resource) (capacity : Resource → ℚ)
    (x : Quote → ℚ) : Prop :=
  (∀ q, 0 ≤ x q) ∧ ∀ r, aggregate m x r ≤ capacity r

omit [Fintype Resource] in
/-- Any number of representations of one resource consume one common capacity, not one copy
of that capacity per representation. No equality of cash flows is needed for this result. -/
theorem one_resource_one_capacity (m : Representation Quote Resource)
    (capacity : Resource → ℚ) (x : Quote → ℚ) (r : Resource)
    (hall : ∀ q, m.resource q = r) (hx : WithinCapacity m capacity x) :
    (∑ q, m.units q * x q) ≤ capacity r := by
  have h := hx.2 r
  simpa only [aggregate, hall, ite_true] using h

end Aggregation

/-- A section chooses a quotation for every resource. Its right-inverse law is about identity
alone; permissions and executable quantity increments are deliberately separate. -/
structure RepresentativeSection (m : Representation Quote Resource) where
  choose : Resource → Quote
  resource_choose : ∀ r, m.resource (choose r) = r

/-- A resource allocation expressed through the selected quotations, dividing by each selected
quotation's positive number of resource units. All unselected quotation quantities are zero. -/
def representativePlan [DecidableEq Quote] (m : Representation Quote Resource)
    (s : RepresentativeSection m) (y : Resource → ℚ) (q : Quote) : ℚ :=
  if s.choose (m.resource q) = q then y (m.resource q) / m.units q else 0

section Representatives

variable [Fintype Quote] [Fintype Resource] [DecidableEq Quote] [DecidableEq Resource]
variable {ObjectiveValue : Type*}

omit [Fintype Quote] [Fintype Resource] [DecidableEq Resource] in
theorem representativePlan_selected (m : Representation Quote Resource)
    (s : RepresentativeSection m) (y : Resource → ℚ) (r : Resource) :
    representativePlan m s y (s.choose r) = y r / m.units (s.choose r) := by
  simp only [representativePlan, s.resource_choose, ite_true]

omit [Fintype Resource] in
/-- Reconstructing through a section uses exactly the original amount of every resource. -/
theorem aggregate_representativePlan (m : Representation Quote Resource)
    (s : RepresentativeSection m) (y : Resource → ℚ) :
    aggregate m (representativePlan m s y) = y := by
  funext r
  unfold aggregate
  rw [Finset.sum_eq_single (s.choose r)]
  · simp only [s.resource_choose, ite_true, representativePlan_selected]
    have hn : m.units (s.choose r) ≠ 0 := ne_of_gt (m.units_pos _)
    calc
      m.units (s.choose r) * (y r / m.units (s.choose r)) =
          y r * (m.units (s.choose r) / m.units (s.choose r)) := by ring
      _ = y r := by rw [div_self hn, mul_one]
  · intro q _ hq
    by_cases hr : m.resource q = r
    · simp only [hr, ite_true, representativePlan, Ne.symm hq, ite_false, mul_zero]
    · simp only [hr, ite_false]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

omit [Fintype Quote] [Fintype Resource] [DecidableEq Resource] in
theorem representativePlan_nonnegative (m : Representation Quote Resource)
    (s : RepresentativeSection m) (y : Resource → ℚ) (hy : ∀ r, 0 ≤ y r) :
    ∀ q, 0 ≤ representativePlan m s y q := by
  intro q
  unfold representativePlan
  split_ifs
  · exact div_nonneg (hy _) (le_of_lt (m.units_pos q))
  · exact le_rfl

/-- Only the selected quotation for each resource has a nonzero quantity. -/
def UsesRepresentatives (m : Representation Quote Resource) (s : RepresentativeSection m)
    (x : Quote → ℚ) : Prop :=
  ∀ q, s.choose (m.resource q) ≠ q → x q = 0

omit [Fintype Quote] [Fintype Resource] [DecidableEq Resource] in
theorem representativePlan_uses_representatives (m : Representation Quote Resource)
    (s : RepresentativeSection m) (y : Resource → ℚ) :
    UsesRepresentatives m s (representativePlan m s y) := by
  intro q hq
  simp only [representativePlan, hq, ite_false]

omit [Fintype Resource] in
theorem representatives_preserve_capacity (m : Representation Quote Resource)
    (s : RepresentativeSection m) (capacity : Resource → ℚ) (x : Quote → ℚ)
    (hx : WithinCapacity m capacity x) :
    WithinCapacity m capacity (representativePlan m s (aggregate m x)) := by
  refine ⟨representativePlan_nonnegative m s _ (aggregate_nonnegative m x hx.1), ?_⟩
  intro r
  rw [aggregate_representativePlan]
  exact hx.2 r

theorem representatives_preserve_cash (m : Representation Quote Resource)
    (s : RepresentativeSection m) (quoteAmounts : Quote → Coordinate → ℚ)
    (resourceAmounts : Resource → Coordinate → ℚ)
    (hunits : ∀ q c, quoteAmounts q c = m.units q * resourceAmounts (m.resource q) c)
    (x : Quote → ℚ) :
    cash quoteAmounts (representativePlan m s (aggregate m x)) = cash quoteAmounts x := by
  rw [cash_aggregate_of_unit_conversion m quoteAmounts resourceAmounts hunits,
    aggregate_representativePlan,
    cash_aggregate_of_unit_conversion m quoteAmounts resourceAmounts hunits]

theorem representatives_preserve_prefix_solvency (m : Representation Quote Resource)
    (s : RepresentativeSection m) (quoteAmounts : Quote → Coordinate → ℚ)
    (resourceAmounts : Resource → Coordinate → ℚ)
    (hunits : ∀ q c, quoteAmounts q c = m.units q * resourceAmounts (m.resource q) c)
    (opening maintenance : Coordinate → ℚ) (x : Quote → ℚ) :
    PrefixSolvent opening maintenance
        (cash quoteAmounts (representativePlan m s (aggregate m x))) ↔
      PrefixSolvent opening maintenance (cash quoteAmounts x) := by
  rw [representatives_preserve_cash m s quoteAmounts resourceAmounts hunits x]

/-- Route permission, quantity increments and joint execution restrictions are independent of
capacity. `jointExecution` can retain package, concurrency and order-lifecycle restrictions. -/
def Feasible (m : Representation Quote Resource) (capacity : Resource → ℚ)
    (routeAllowed : Quote → Prop) (quantityAllowed : Quote → ℚ → Prop)
    (jointExecution : (Quote → ℚ) → Prop) (x : Quote → ℚ) : Prop :=
  WithinCapacity m capacity x ∧
    (∀ q, x q ≠ 0 → routeAllowed q) ∧
    (∀ q, quantityAllowed q (x q)) ∧ jointExecution x

/-- The separate obligations for replacing a feasible plan by selected quotations. These must
come from the applicable route and execution terms. They assume no cash-flow, capacity, or
objective equality. In particular, positive unit conversions do not prove the quantity premise. -/
structure SectionExecution (m : Representation Quote Resource) (s : RepresentativeSection m)
    (capacity : Resource → ℚ) (routeAllowed : Quote → Prop)
    (quantityAllowed : Quote → ℚ → Prop) (jointExecution : (Quote → ℚ) → Prop) : Prop where
  selected_routes : ∀ r, routeAllowed (s.choose r)
  zero_quantities : ∀ q, quantityAllowed q 0
  selected_quantities : ∀ x, Feasible m capacity routeAllowed quantityAllowed jointExecution x →
    ∀ r, quantityAllowed (s.choose r) (aggregate m x r / m.units (s.choose r))
  joint_execution : ∀ x, Feasible m capacity routeAllowed quantityAllowed jointExecution x →
    jointExecution (representativePlan m s (aggregate m x))

omit [Fintype Resource] in
theorem representatives_preserve_feasibility (m : Representation Quote Resource)
    (s : RepresentativeSection m) (capacity : Resource → ℚ) (routeAllowed : Quote → Prop)
    (quantityAllowed : Quote → ℚ → Prop) (jointExecution : (Quote → ℚ) → Prop)
    (hlicense : SectionExecution m s capacity routeAllowed quantityAllowed jointExecution)
    (x : Quote → ℚ) (hx : Feasible m capacity routeAllowed quantityAllowed jointExecution x) :
    Feasible m capacity routeAllowed quantityAllowed jointExecution
      (representativePlan m s (aggregate m x)) := by
  refine ⟨representatives_preserve_capacity m s capacity x hx.1, ?_, ?_,
    hlicense.joint_execution x hx⟩
  · intro q hn
    by_cases hq : s.choose (m.resource q) = q
    · rw [← hq]
      exact hlicense.selected_routes _
    · exact False.elim (hn (by simp only [representativePlan, hq, ite_false]))
  · intro q
    by_cases hq : s.choose (m.resource q) = q
    · rw [← hq, representativePlan_selected]
      exact hlicense.selected_quantities x hx _
    · simp only [representativePlan, hq, ite_false]
      exact hlicense.zero_quantities q

/-- Removing unselected representations loses no attainable cash-vector objective when the
section's independent execution obligations hold. Every original feasible value is attained by
an explicit feasible representative plan, rather than only bounded by a relaxation. -/
theorem attainable_objective_iff (m : Representation Quote Resource)
    (s : RepresentativeSection m) (capacity : Resource → ℚ) (routeAllowed : Quote → Prop)
    (quantityAllowed : Quote → ℚ → Prop) (jointExecution : (Quote → ℚ) → Prop)
    (hlicense : SectionExecution m s capacity routeAllowed quantityAllowed jointExecution)
    (quoteAmounts : Quote → Coordinate → ℚ) (resourceAmounts : Resource → Coordinate → ℚ)
    (hunits : ∀ q c, quoteAmounts q c = m.units q * resourceAmounts (m.resource q) c)
    (objective : (Coordinate → ℚ) → ObjectiveValue) (value : ObjectiveValue) :
    (∃ x, Feasible m capacity routeAllowed quantityAllowed jointExecution x ∧
      objective (cash quoteAmounts x) = value) ↔
    (∃ x, Feasible m capacity routeAllowed quantityAllowed jointExecution x ∧
      UsesRepresentatives m s x ∧ objective (cash quoteAmounts x) = value) := by
  constructor
  · rintro ⟨x, hx, hv⟩
    refine ⟨representativePlan m s (aggregate m x),
      representatives_preserve_feasibility m s capacity routeAllowed quantityAllowed
        jointExecution hlicense x hx,
      representativePlan_uses_representatives m s _, ?_⟩
    rw [representatives_preserve_cash m s quoteAmounts resourceAmounts hunits x]
    exact hv
  · rintro ⟨x, hx, _, hv⟩
    exact ⟨x, hx, hv⟩

/-- Both lower and upper objective bounds survive removal of redundant representations. -/
theorem objective_bounds_iff [Preorder ObjectiveValue] (m : Representation Quote Resource)
    (s : RepresentativeSection m) (capacity : Resource → ℚ) (routeAllowed : Quote → Prop)
    (quantityAllowed : Quote → ℚ → Prop) (jointExecution : (Quote → ℚ) → Prop)
    (hlicense : SectionExecution m s capacity routeAllowed quantityAllowed jointExecution)
    (quoteAmounts : Quote → Coordinate → ℚ) (resourceAmounts : Resource → Coordinate → ℚ)
    (hunits : ∀ q c, quoteAmounts q c = m.units q * resourceAmounts (m.resource q) c)
    (objective : (Coordinate → ℚ) → ObjectiveValue) (lower upper : ObjectiveValue) :
    (∀ x, Feasible m capacity routeAllowed quantityAllowed jointExecution x →
      lower ≤ objective (cash quoteAmounts x) ∧ objective (cash quoteAmounts x) ≤ upper) ↔
    (∀ x, Feasible m capacity routeAllowed quantityAllowed jointExecution x →
      UsesRepresentatives m s x →
      lower ≤ objective (cash quoteAmounts x) ∧ objective (cash quoteAmounts x) ≤ upper) := by
  constructor
  · intro h x hx _
    exact h x hx
  · intro h x hx
    obtain ⟨y, hy, hrep, heq⟩ :=
      (attainable_objective_iff m s capacity routeAllowed quantityAllowed jointExecution hlicense
        quoteAmounts resourceAmounts hunits objective (objective (cash quoteAmounts x))).mp
        ⟨x, hx, rfl⟩
    simpa only [heq] using h y hy hrep

end Representatives

/-! ## Quantity granularity and controls -/

/-- An executable amount is a whole nonnegative number of lots. -/
def OnLot (lot amount : ℚ) : Prop := ∃ n : ℕ, amount = (n : ℚ) * lot

/-- A selected quotation can express every resource lot when its scaled lot is exactly the
resource lot. Arbitrary positive conversions alone do not supply this condition. -/
theorem selected_lot_conversion (units quoteLot resourceLot amount : ℚ)
    (hu : 0 < units) (hlot : units * quoteLot = resourceLot)
    (hamount : OnLot resourceLot amount) : OnLot quoteLot (amount / units) := by
  obtain ⟨n, hn⟩ := hamount
  refine ⟨n, ?_⟩
  apply (div_eq_iff (ne_of_gt hu)).mpr
  rw [hn, ← hlot]
  ring

/-- A two-unit representative cannot execute a one-unit alternative. A section without its
quantity obligation can delete a feasible trade even when resource identity and price agree. -/
theorem one_unit_not_on_two_unit_lot : ¬ OnLot 2 1 := by
  rintro ⟨n, hn⟩
  rcases Nat.eq_zero_or_pos n with hzero | hpos
  · subst n
    norm_num at hn
  · have hnNat : 1 ≤ n := hpos
    have hge : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hnNat
    linarith

def independentResources : Representation Bool Bool where
  resource := id
  units := fun _ => 1
  units_pos := fun _ => by norm_num

def repeatedResource (Quote : Type*) : Representation Quote Unit where
  resource := fun _ => ()
  units := fun _ => 1
  units_pos := fun _ => by norm_num

def binaryPayoff (claim outcome : Bool) : ℚ := if claim = outcome then 1 else 0

/-- Two complementary claims can have two independent executable resources. Buying one unit
of each fits their two capacities; falsely merging them into one unit-capacity resource deletes
that alternative. The payoff relation supplies no premise identifying the orders. -/
theorem complementary_payoffs_do_not_identify_resources :
    (∀ outcome, binaryPayoff false outcome + binaryPayoff true outcome = 1) ∧
    independentResources.resource false ≠ independentResources.resource true ∧
    WithinCapacity independentResources (fun _ => 1) (fun _ => 1) ∧
    ¬ WithinCapacity (repeatedResource Bool) (fun _ => 1) (fun _ => 1) := by
  refine ⟨?_, by decide, ?_, ?_⟩
  · intro outcome
    cases outcome <;> norm_num [binaryPayoff]
  · constructor
    · intro q
      norm_num
    · intro r
      cases r <;> norm_num [aggregate, independentResources, Fintype.sum_bool]
  · intro h
    have hc := h.2 ()
    norm_num [aggregate, repeatedResource, Fintype.sum_bool] at hc

/-- The same resource displayed once on each of two feeds still admits a single full use. -/
theorem repeated_resource_one_use_feasible :
    WithinCapacity (repeatedResource Bool) (fun _ => 1)
      (fun q => if q then 1 else 0) := by
  constructor
  · intro q
    cases q <;> norm_num
  · intro r
    cases r
    norm_num [aggregate, repeatedResource, Fintype.sum_bool]

end SemArb.World.LiquidityRepresentation
