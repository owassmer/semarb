import SemArb.Realization.PolicyInterval

/-! Source expressions are substituted into one shared state, control and world environment.
The extracted operator preserves the complete expressions, occurrence conditions and cash
prefixes. Missing source bindings reject the program instead of supplying a numeric value. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace SemArb.Realization.PolicyOperator

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers
open scoped BigOperators

abbrev Expression := amount.ScalarExpr Std.Usize

def lowerOption {α : Type} : Option α → opt.Opt α
  | none => .None
  | some value => .Some value

theorem expression_clone_eq (expression : Expression) :
    amount.ScalarExpr.Insts.CoreCloneClone.clone core.clone.CloneUsize expression = ok expression := by
  induction expression <;>
    simp_all [amount.ScalarExpr.Insts.CoreCloneClone.clone, q_clone_eq, posQ_clone_eq,
      amount.Rounding.Insts.CoreCloneClone.clone, core.clone.impls.CloneUsize.clone]

/-- Ordinary simultaneous substitution, with failure precisely at an undefined input. -/
def substitute (expression : Expression) (inputs : List Expression) : Option Expression :=
  match expression with
  | .Const q => some (.Const q)
  | .Input i => inputs[i.val]?
  | .Add a b => (substitute a inputs).bind fun va =>
      (substitute b inputs).bind fun vb => some (.Add va vb)
  | .Mul a b => (substitute a inputs).bind fun va =>
      (substitute b inputs).bind fun vb => some (.Mul va vb)
  | .Neg a => (substitute a inputs).bind fun va => some (.Neg va)
  | .DivOr a b o => (substitute a inputs).bind fun va =>
      (substitute b inputs).bind fun vb => (substitute o inputs).bind fun vo => some (.DivOr va vb vo)
  | .Least a b => (substitute a inputs).bind fun va =>
      (substitute b inputs).bind fun vb => some (.Least va vb)
  | .Greatest a b => (substitute a inputs).bind fun va =>
      (substitute b inputs).bind fun vb => some (.Greatest va vb)
  | .IfLe a b y n => (substitute a inputs).bind fun va =>
      (substitute b inputs).bind fun vb => (substitute y inputs).bind fun vy =>
      (substitute n inputs).bind fun vn => some (.IfLe va vb vy vn)
  | .Round mode quantum a => (substitute a inputs).bind fun va => some (.Round mode quantum va)

theorem substitute_expression_eq (expression : Expression) (inputs : Slice Expression) :
    policy_operator.substitute_expression expression inputs =
      ok (lowerOption (substitute expression inputs.val)) := by
  induction expression with
  | Const q => simp [policy_operator.substitute_expression, substitute, lowerOption, q_clone_eq]
  | Input i =>
    rw [policy_operator.substitute_expression]
    by_cases hi : i.val < inputs.val.length
    · have hnot : ¬ i >= Slice.len inputs := by simpa [Slice.len] using Nat.not_le_of_gt hi
      rw [ite_eq_right hnot, eq_ok_of_spec_eq (Slice.index_usize_spec inputs i hi)]
      simp [expression_clone_eq, substitute, lowerOption, List.getElem?_eq_getElem hi]
    · have hge : i >= Slice.len inputs := by simpa [Slice.len] using Nat.le_of_not_gt hi
      rw [ite_eq_left hge]
      simp [substitute, lowerOption, List.getElem?_eq_none (Nat.le_of_not_gt hi)]
  | Add a b iha ihb | Mul a b iha ihb | Least a b iha ihb | Greatest a b iha ihb =>
    cases ha : substitute a inputs.val <;> cases hb : substitute b inputs.val <;>
      simp [policy_operator.substitute_expression, iha, ihb, substitute, ha, hb, lowerOption]
  | Neg a ih =>
    cases ha : substitute a inputs.val <;>
      simp [policy_operator.substitute_expression, ih, substitute, ha, lowerOption]
  | DivOr a b o iha ihb iho =>
    cases ha : substitute a inputs.val <;> cases hb : substitute b inputs.val <;>
      cases ho : substitute o inputs.val <;>
        simp [policy_operator.substitute_expression, iha, ihb, iho, substitute, ha, hb, ho, lowerOption]
  | IfLe a b y n iha ihb ihy ihn =>
    cases ha : substitute a inputs.val <;> cases hb : substitute b inputs.val <;>
      cases hy : substitute y inputs.val <;> cases hn : substitute n inputs.val <;>
        simp [policy_operator.substitute_expression, iha, ihb, ihy, ihn, substitute,
          ha, hb, hy, hn, lowerOption]
  | Round mode quantum a ih =>
    cases ha : substitute a inputs.val <;>
      simp [policy_operator.substitute_expression, ih, substitute, ha, lowerOption, posQ_clone_eq]

def InputsWF (inputs : List Expression) : Prop := ∀ expression ∈ inputs, ScalarExprWF expression

/-- The total mathematical environment is used only at defined source inputs. Substitution
rejects an expression naming an index outside this list. -/
def inputEnv (inputs : List Expression) (hwf : InputsWF inputs) (env : Std.Usize → ℚ)
    (index : Std.Usize) : ℚ :=
  if hi : index.val < inputs.length then
    (absScalarExpr id (inputs[index.val]'hi) (hwf _ (List.getElem_mem hi))).eval env
  else 0

theorem substitute_semantics (expression : Expression) (inputs : List Expression)
    (he : ScalarExprWF expression) (hin : InputsWF inputs) (output : Expression)
    (hsub : substitute expression inputs = some output) :
    ∃ hout : ScalarExprWF output, ∀ env : Std.Usize → ℚ,
      (absScalarExpr id output hout).eval env =
        (absScalarExpr id expression he).eval (inputEnv inputs hin env) := by
  induction expression generalizing output with
  | Const q =>
    simp only [substitute, Option.some.injEq] at hsub
    subst output
    exact ⟨he, fun _ => rfl⟩
  | Input i =>
    by_cases hi : i.val < inputs.length
    · simp only [substitute, List.getElem?_eq_getElem hi, Option.some.injEq] at hsub
      subst output
      exact ⟨hin _ (List.getElem_mem hi), by intro env; simp [absScalarExpr,
        SemArb.World.ScalarExpr.eval, inputEnv, hi]⟩
    · simp [substitute, List.getElem?_eq_none (Nat.le_of_not_gt hi)] at hsub
  | Add a b iha ihb | Mul a b iha ihb | Least a b iha ihb | Greatest a b iha ihb =>
    simp only [substitute, Option.bind_eq_some_iff, Option.some.injEq] at hsub
    rcases hsub with ⟨va, hva, vb, hvb, rfl⟩
    obtain ⟨ha, hea⟩ := iha he.1 va hva
    obtain ⟨hb, heb⟩ := ihb he.2 vb hvb
    refine ⟨⟨ha, hb⟩, ?_⟩
    intro env
    simp only [absScalarExpr, SemArb.World.ScalarExpr.eval, hea env, heb env]
  | Neg a ih =>
    simp only [substitute, Option.bind_eq_some_iff, Option.some.injEq] at hsub
    rcases hsub with ⟨va, hva, rfl⟩
    obtain ⟨ha, hea⟩ := ih he va hva
    refine ⟨ha, ?_⟩
    intro env
    simp only [absScalarExpr, SemArb.World.ScalarExpr.eval, hea env]
  | DivOr a b o iha ihb iho =>
    simp only [substitute, Option.bind_eq_some_iff, Option.some.injEq] at hsub
    rcases hsub with ⟨va, hva, vb, hvb, vo, hvo, rfl⟩
    obtain ⟨ha, hea⟩ := iha he.1 va hva
    obtain ⟨hb, heb⟩ := ihb he.2.1 vb hvb
    obtain ⟨ho, heo⟩ := iho he.2.2 vo hvo
    refine ⟨⟨ha, hb, ho⟩, ?_⟩
    intro env
    simp only [absScalarExpr, SemArb.World.ScalarExpr.eval, hea env, heb env, heo env]
  | IfLe a b y n iha ihb ihy ihn =>
    simp only [substitute, Option.bind_eq_some_iff, Option.some.injEq] at hsub
    rcases hsub with ⟨va, hva, vb, hvb, vy, hvy, vn, hvn, rfl⟩
    obtain ⟨ha, hea⟩ := iha he.1 va hva
    obtain ⟨hb, heb⟩ := ihb he.2.1 vb hvb
    obtain ⟨hy, hey⟩ := ihy he.2.2.1 vy hvy
    obtain ⟨hn, hen⟩ := ihn he.2.2.2 vn hvn
    refine ⟨⟨ha, hb, hy, hn⟩, ?_⟩
    intro env
    simp only [absScalarExpr, SemArb.World.ScalarExpr.eval, hea env, heb env, hey env, hen env]
  | Round mode quantum a ih =>
    simp only [substitute, Option.bind_eq_some_iff, Option.some.injEq] at hsub
    rcases hsub with ⟨va, hva, rfl⟩
    obtain ⟨ha, hea⟩ := ih he.2 va hva
    refine ⟨⟨he.1, ha⟩, ?_⟩
    intro env
    simp only [absScalarExpr, SemArb.World.ScalarExpr.eval, hea env]

/-- Successful extracted substitution preserves the source expression at every valuation of
the shared coordinates. The claim covers the complete grammar, including branch and rounding. -/
theorem substitute_expression_sound (expression : Expression) (inputs : Slice Expression)
    (he : ScalarExprWF expression) (hin : InputsWF inputs.val) (output : Expression)
    (hresult : policy_operator.substitute_expression expression inputs = ok (.Some output)) :
    ∃ hout : ScalarExprWF output, ∀ env : Std.Usize → ℚ,
      (absScalarExpr id output hout).eval env =
        (absScalarExpr id expression he).eval (inputEnv inputs.val hin env) := by
  rw [substitute_expression_eq] at hresult
  cases hs : substitute expression inputs.val with
  | none => simp [hs, lowerOption] at hresult
  | some result =>
    have heq : result = output := by simpa [hs, lowerOption] using hresult
    subst result
    exact substitute_semantics expression inputs.val he hin output hs

theorem constant_expression_eq (value : num.Q) :
    policy_operator.constant_expression value = ok (.Const value) := by
  simp [policy_operator.constant_expression, q_clone_eq]

theorem add_expression_eq (a b : Expression) :
    policy_operator.add_expression a b = ok (.Add a b) := by
  simp [policy_operator.add_expression, expression_clone_eq]

theorem subtract_expression_eq (a b : Expression) :
    policy_operator.subtract_expression a b = ok (.Add a (.Neg b)) := by
  simp [policy_operator.subtract_expression, expression_clone_eq]

def posting (source : policy_operator.SymbolicPosting) : Option Expression :=
  if source.inputs.val.length = source.term.input_count.val then
    (substitute source.term.expression source.inputs.val).map fun value =>
      .IfLe source.occurs (.Const .Zero) (.Const .Zero) value
  else none

theorem posting_expression_eq (source : policy_operator.SymbolicPosting) :
    policy_operator.posting_expression source = ok (lowerOption (posting source)) := by
  have hderef : (alloc.vec.Vec.deref source.inputs).val = source.inputs.val := by
    simp [alloc.vec.Vec.deref]
  unfold policy_operator.posting_expression
  simp only [substitute_expression_eq, hderef]
  by_cases hlen : source.inputs.val.length = source.term.input_count.val
  · cases hs : substitute source.term.expression source.inputs.val <;>
      simp [hs, posting, hlen, lowerOption, expression_clone_eq,
        constant_expression_eq, num.Q.zero]
  · have hsize : alloc.vec.Vec.len source.inputs ≠ source.term.input_count := by
      intro heq
      exact hlen (by simpa [alloc.vec.Vec.len] using congrArg UScalar.val heq)
    simp [hsize, posting, hlen, lowerOption]

def PostingWF (source : policy_operator.SymbolicPosting) : Prop :=
  ScalarExprWF source.occurs ∧ ScalarExprWF source.term.expression ∧ InputsWF source.inputs.val

def postingValue (source : policy_operator.SymbolicPosting) (hwf : PostingWF source)
    (env : Std.Usize → ℚ) : ℚ :=
  if (absScalarExpr id source.occurs hwf.1).eval env ≤ 0 then 0 else
    (absScalarExpr id source.term.expression hwf.2.1).eval (inputEnv source.inputs.val hwf.2.2 env)

def Represents (expression : Expression) (value : (Std.Usize → ℚ) → ℚ) : Prop :=
  ∃ hwf : ScalarExprWF expression, ∀ env,
    (absScalarExpr id expression hwf).eval env = value env

theorem posting_semantics (source : policy_operator.SymbolicPosting) (hwf : PostingWF source)
    (output : Expression) (hresult : posting source = some output) :
    source.inputs.val.length = source.term.input_count.val ∧
      Represents output (postingValue source hwf) := by
  unfold posting at hresult
  split at hresult
  next hlen =>
    simp only [Option.map_eq_some_iff] at hresult
    rcases hresult with ⟨value, hvalue, rfl⟩
    obtain ⟨hv, hev⟩ := substitute_semantics source.term.expression source.inputs.val
      hwf.2.1 hwf.2.2 value hvalue
    refine ⟨hlen, ⟨⟨hwf.1, by trivial, by trivial, hv⟩, ?_⟩⟩
    intro env
    simp [absScalarExpr, SemArb.World.ScalarExpr.eval, postingValue, absQ, hev env]
  next hlen => simp at hresult

/-- A source posting contributes its full term exactly when its occurrence predicate is
positive. The occurrence coordinate is a condition, never a fractional settlement multiplier. -/
theorem posting_expression_spec (source : policy_operator.SymbolicPosting) (hwf : PostingWF source) :
    policy_operator.posting_expression source ⦃ result =>
      match result with
      | .None => True
      | .Some output => source.inputs.val.length = source.term.input_count.val ∧
          Represents output (postingValue source hwf) ∧ posting source = some output ⦄ := by
  rw [posting_expression_eq, spec_ok]
  cases hp : posting source with
  | none => trivial
  | some value => exact ⟨(posting_semantics source hwf value hp).1,
      (posting_semantics source hwf value hp).2, rfl⟩

theorem represents_add (a b : Expression) (f g : (Std.Usize → ℚ) → ℚ)
    (ha : Represents a f) (hb : Represents b g) :
    Represents (.Add a b) (fun env => f env + g env) := by
  obtain ⟨hwa, hfa⟩ := ha
  obtain ⟨hwb, hfb⟩ := hb
  refine ⟨⟨hwa, hwb⟩, ?_⟩
  intro env
  simp only [absScalarExpr, SemArb.World.ScalarExpr.eval, hfa env, hfb env]

theorem represents_subtract (a b : Expression) (f g : (Std.Usize → ℚ) → ℚ)
    (ha : Represents a f) (hb : Represents b g) :
    Represents (.Add a (.Neg b)) (fun env => f env - g env) := by
  obtain ⟨hwa, hfa⟩ := ha
  obtain ⟨hwb, hfb⟩ := hb
  refine ⟨⟨hwa, hwb⟩, ?_⟩
  intro env
  simp only [absScalarExpr, SemArb.World.ScalarExpr.eval, hfa env, hfb env, sub_eq_add_neg]

theorem represents_congr (expression : Expression) (f g : (Std.Usize → ℚ) → ℚ)
    (hf : Represents expression f) (hfg : ∀ env, f env = g env) : Represents expression g := by
  obtain ⟨hwf, hvalue⟩ := hf
  exact ⟨hwf, fun env => (hvalue env).trans (hfg env)⟩

def PathWF (path : policy_operator.SymbolicPath) : Prop :=
  ScalarExprWF path.opening ∧ ∀ source ∈ path.postings.val, PostingWF source

/-- The source program for a particular prefix, before evaluation or interval checking. -/
def prefixProgram (path : policy_operator.SymbolicPath) : Nat → Option Expression
  | 0 => some path.opening
  | index + 1 => (prefixProgram path index).bind fun previous =>
      path.postings.val[index]?.bind fun source =>
      (posting source).map fun value => .Add previous value

def postingValueAt (path : policy_operator.SymbolicPath) (hwf : PathWF path)
    (index : Nat) (env : Std.Usize → ℚ) : ℚ :=
  if hi : index < path.postings.val.length then
    postingValue (path.postings.val[index]'hi) (hwf.2 _ (List.getElem_mem hi)) env
  else 0

def prefixValue (path : policy_operator.SymbolicPath) (hwf : PathWF path)
    (count : Nat) (env : Std.Usize → ℚ) : ℚ :=
  (absScalarExpr id path.opening hwf.1).eval env +
    ∑ index ∈ Finset.range count, postingValueAt path hwf index env

def PrefixesRepresent (expressions : alloc.vec.Vec Expression) (path : policy_operator.SymbolicPath)
    (hwf : PathWF path) (count : Nat) : Prop :=
  expressions.val.length = count + 1 ∧ ∀ index, ∀ hi : index < expressions.val.length,
    Represents (expressions.val[index]'hi) (prefixValue path hwf index) ∧
      prefixProgram path index = some (expressions.val[index]'hi)

theorem prefixValue_succ (path : policy_operator.SymbolicPath) (hwf : PathWF path)
    (index : Nat) (hi : index < path.postings.val.length) (env : Std.Usize → ℚ) :
    prefixValue path hwf (index + 1) env = prefixValue path hwf index env +
      postingValue (path.postings.val[index]'hi) (hwf.2 _ (List.getElem_mem hi)) env := by
  simp [prefixValue, Finset.sum_range_succ, postingValueAt, hi, add_assoc]

theorem path_prefixes_loop_spec (path : policy_operator.SymbolicPath) (hwf : PathWF path)
    (prefixes : alloc.vec.Vec Expression) (cash : Expression) (index : Std.Usize) (valid : Bool)
    (hcap : path.postings.val.length + 1 < Usize.max)
    (hi : index.val ≤ path.postings.val.length)
    (hinv : valid = true → PrefixesRepresent prefixes path hwf index.val ∧
      Represents cash (prefixValue path hwf index.val) ∧ prefixProgram path index.val = some cash) :
    policy_operator.path_prefixes_loop path.postings prefixes cash index valid ⦃ result =>
      result.2 = true → PrefixesRepresent result.1 path hwf path.postings.val.length ⦄ := by
  unfold policy_operator.path_prefixes_loop
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec Expression × Expression × Std.Usize × Bool =>
      path.postings.val.length - s.2.2.1.val)
    (inv := fun s => s.2.2.1.val ≤ path.postings.val.length ∧ (s.2.2.2 = true →
      PrefixesRepresent s.1 path hwf s.2.2.1.val ∧ Represents s.2.1 (prefixValue path hwf s.2.2.1.val) ∧
        prefixProgram path s.2.2.1.val = some s.2.1))
  · rintro ⟨current, amount, i, active⟩ ⟨hile, hcurrent⟩
    dsimp only at *
    unfold policy_operator.path_prefixes_loop.body
    by_cases hlt : i < alloc.vec.Vec.len path.postings
    · rw [ite_eq_left hlt]
      have hit : i.val < path.postings.val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases active with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        obtain ⟨hprefix, hamount, hprogram⟩ := hcurrent rfl
        rw [alloc.vec.Vec.index_slice_index,
          eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec path.postings i hit)]
        simp only [ok_bind]
        apply WP.spec_bind (posting_expression_spec _ (hwf.2 _ (List.getElem_mem hit)))
        intro result hresult
        cases result with
        | None =>
          simp only [ok_bind]
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro next hnext
          have hnextv : next.val = i.val + 1 := by simpa using hnext
          rw [spec_ok]
          dsimp only
          exact ⟨⟨by omega, by simp⟩, by omega⟩
        | Some value =>
          simp only [add_expression_eq, ok_bind, expression_clone_eq,
            Aeneas.Std.bind_assoc]
          have hnew : Represents (.Add amount value) (prefixValue path hwf (i.val + 1)) :=
            represents_congr _ _ _ (represents_add _ _ _ _ hamount hresult.2.1)
              (fun env => (prefixValue_succ path hwf i.val hit env).symm)
          have hnewProgram : prefixProgram path (i.val + 1) = some (.Add amount value) := by
            simp [prefixProgram, hprogram, List.getElem?_eq_getElem hit, hresult.2.2]
          have hspace : current.val.length < Usize.max := by
            have hlen := hprefix.1
            omega
          apply WP.spec_bind (alloc.vec.Vec.push_spec current _ hspace)
          intro pushed hpushed
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro next hnext
          have hnextv : next.val = i.val + 1 := by simpa using hnext
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro _
          constructor
          · constructor
            · simp [hpushed, hprefix.1, hnextv]
            · intro j hj
              by_cases hjold : j < current.val.length
              · simpa [hpushed, List.getElem_append_left hjold] using hprefix.2 j hjold
              · have hjeq : j = current.val.length := by
                  rw [hpushed, List.length_append] at hj
                  simp only [List.length_singleton] at hj
                  omega
                subst j
                simpa [hpushed, List.getElem_append_right (le_refl current.val.length), hprefix.1]
                  using And.intro hnew hnewProgram
          · simpa [hnextv] using And.intro hnew hnewProgram
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = path.postings.val.length := by
        have : ¬i.val < path.postings.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      intro hactive
      simpa [hend] using (hcurrent hactive).1
  · exact ⟨hi, hinv⟩

/-- Every returned expression is the opening plus all source occurrences in its prefix,
evaluated in the same coordinate environment. The final output contains every prefix. -/
theorem path_prefixes_spec (path : policy_operator.SymbolicPath) (hwf : PathWF path)
    (hcap : path.postings.val.length + 1 < Usize.max) :
    policy_operator.path_prefixes path ⦃ result =>
      match result with
      | .None => True
      | .Some expressions => PrefixesRepresent expressions path hwf path.postings.val.length ⦄ := by
  unfold policy_operator.path_prefixes
  simp only [expression_clone_eq, ok_bind]
  apply WP.spec_bind (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Expression) path.opening (by simp; omega))
  intro initial hinitial
  have hopen : Represents path.opening (prefixValue path hwf 0) :=
    ⟨hwf.1, by intro env; simp [prefixValue]⟩
  apply WP.spec_bind (path_prefixes_loop_spec path hwf initial path.opening 0#usize true hcap
    (by simp) (by
      intro _
      refine ⟨⟨by simp [hinitial], ?_⟩, hopen, rfl⟩
      intro i hi
      have hi0 : i = 0 := by simp [hinitial] at hi; omega
      subst i
      simpa [hinitial, prefixProgram] using hopen))
  rintro ⟨expressions, valid⟩ hresult
  cases valid with
  | false => simp
  | true => simpa using hresult rfl

def sequenceValue (expressions : List Expression) (hwf : InputsWF expressions)
    (index : Nat) (env : Std.Usize → ℚ) : ℚ :=
  if hi : index < expressions.length then
    (absScalarExpr id (expressions[index]'hi) (hwf _ (List.getElem_mem hi))).eval env
  else 0

def surplusValue (path : policy_operator.SymbolicPath) (hwf : PathWF path)
    (maintenance : Slice Expression) (hm : InputsWF maintenance.val)
    (index : Nat) (env : Std.Usize → ℚ) : ℚ :=
  prefixValue path hwf index env - sequenceValue maintenance.val hm index env

def surplusProgram (path : policy_operator.SymbolicPath) (maintenance : List Expression)
    (index : Nat) : Option Expression :=
  (prefixProgram path index).bind fun cash =>
    maintenance[index]?.map fun reserve => .Add cash (.Neg reserve)

def SurplusesRepresent (expressions : alloc.vec.Vec Expression) (path : policy_operator.SymbolicPath)
    (hwf : PathWF path) (maintenance : Slice Expression) (hm : InputsWF maintenance.val)
    (count : Nat) : Prop :=
  expressions.val.length = count ∧ ∀ index, ∀ hi : index < expressions.val.length,
    Represents (expressions.val[index]'hi) (surplusValue path hwf maintenance hm index) ∧
      surplusProgram path maintenance.val index = some (expressions.val[index]'hi)

theorem cash_surpluses_loop_spec (path : policy_operator.SymbolicPath) (hwf : PathWF path)
    (prefixes : alloc.vec.Vec Expression) (hp : PrefixesRepresent prefixes path hwf path.postings.val.length)
    (maintenance : Slice Expression) (hm : InputsWF maintenance.val)
    (hlen : maintenance.val.length = prefixes.val.length) (hcap : prefixes.val.length < Usize.max) :
    policy_operator.cash_surpluses_loop maintenance prefixes (alloc.vec.Vec.new Expression) 0#usize
      ⦃ result => SurplusesRepresent result path hwf maintenance hm prefixes.val.length ⦄ := by
  unfold policy_operator.cash_surpluses_loop
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec Expression × Std.Usize => prefixes.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ prefixes.val.length ∧
      SurplusesRepresent s.1 path hwf maintenance hm s.2.val)
  · rintro ⟨current, index⟩ ⟨hile, hcurrent⟩
    dsimp only at *
    unfold policy_operator.cash_surpluses_loop.body
    by_cases hlt : index < alloc.vec.Vec.len prefixes
    · rw [ite_eq_left hlt]
      have hi : index.val < prefixes.val.length := by simpa [alloc.vec.Vec.len] using hlt
      have him : index.val < maintenance.val.length := by omega
      rw [alloc.vec.Vec.index_slice_index,
        eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec prefixes index hi)]
      simp only [ok_bind]
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec maintenance index him)]
      simp only [ok_bind, subtract_expression_eq]
      have hmaintenance : Represents (maintenance.val[index.val]'him)
          (sequenceValue maintenance.val hm index.val) :=
        ⟨hm _ (List.getElem_mem him), by intro env; simp [sequenceValue, him]⟩
      have hnew : Represents (.Add (prefixes.val[index.val]'hi) (.Neg (maintenance.val[index.val]'him)))
          (surplusValue path hwf maintenance hm index.val) :=
        represents_subtract _ _ _ _ (hp.2 index.val hi).1 hmaintenance
      have hnewProgram : surplusProgram path maintenance.val index.val =
          some (.Add (prefixes.val[index.val]'hi) (.Neg (maintenance.val[index.val]'him))) := by
        simp [surplusProgram, (hp.2 index.val hi).2, List.getElem?_eq_getElem him]
      have hspace : current.val.length < Usize.max := by have := hcurrent.1; omega
      apply WP.spec_bind (alloc.vec.Vec.push_spec current _ hspace)
      intro pushed hpushed
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro next hnext
      have hnextv : next.val = index.val + 1 := by simpa using hnext
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ⟨?_, ?_⟩⟩, by omega⟩
      · simp [hpushed, hcurrent.1, hnextv]
      · intro j hj
        by_cases hjold : j < current.val.length
        · simpa [hpushed, List.getElem_append_left hjold] using hcurrent.2 j hjold
        · have hjeq : j = current.val.length := by
            rw [hpushed, List.length_append] at hj
            simp only [List.length_singleton] at hj
            omega
          subst j
          simpa [hpushed, List.getElem_append_right (le_refl current.val.length), hcurrent.1]
            using And.intro hnew hnewProgram
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = prefixes.val.length := by
        have : ¬index.val < prefixes.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simpa [hend] using hcurrent
  · simp [SurplusesRepresent]

/-- Source maintenance is subtracted from every complete cash prefix before any interval
bound is taken, retaining shared state and execution coordinates in the expression. -/
theorem cash_surpluses_spec (path : policy_operator.SymbolicPath) (hwf : PathWF path)
    (maintenance : Slice Expression) (hm : InputsWF maintenance.val)
    (hcap : path.postings.val.length + 1 < Usize.max) :
    policy_operator.cash_surpluses path maintenance ⦃ result =>
      match result with
      | .None => True
      | .Some expressions => maintenance.val.length = path.postings.val.length + 1 ∧
          SurplusesRepresent expressions path hwf maintenance hm (path.postings.val.length + 1) ⦄ := by
  unfold policy_operator.cash_surpluses
  apply WP.spec_bind (path_prefixes_spec path hwf hcap)
  intro result hresult
  cases result with
  | None => simp
  | Some prefixes =>
    dsimp only
    by_cases hsize : Slice.len maintenance = alloc.vec.Vec.len prefixes
    · simp only [hsize, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hlen : maintenance.val.length = prefixes.val.length := by
        simpa [Slice.len, alloc.vec.Vec.len] using congrArg UScalar.val hsize
      apply WP.spec_bind (cash_surpluses_loop_spec path hwf prefixes hresult maintenance hm hlen
        (by rw [hresult.1]; exact hcap))
      intro output houtput
      rw [spec_ok]
      exact ⟨hlen.trans hresult.1, by simpa [hresult.1] using houtput⟩
    · simp [hsize]

open SemArb.Realization.PolicyInterval

def RegionBounds (intervals : alloc.vec.Vec policy_interval.ScalarInterval)
    (values : Nat → (Std.Usize → ℚ) → ℚ) (bounds : Slice (opt.Opt policy_interval.ScalarInterval))
    (count : Nat) : Prop :=
  intervals.val.length = count ∧ ∀ index, ∀ hi : index < intervals.val.length,
    0 ≤ absQ (intervals.val[index]'hi).lower ∧
      ∀ env, BoxContains bounds env → Between (absQ (intervals.val[index]'hi).lower)
        (absQ (intervals.val[index]'hi).upper) (values index env)

theorem check_cash_region_loop_spec (expressions : alloc.vec.Vec Expression)
    (values : Nat → (Std.Usize → ℚ) → ℚ) (bounds : Slice (opt.Opt policy_interval.ScalarInterval))
    (B : Nat) (hbounds : BoundsRepresentation bounds B)
    (hmeaning : ∀ i, ∀ hi : i < expressions.val.length, Represents (expressions.val[i]'hi) (values i))
    (hresources : ∀ i, ∀ hi : i < expressions.val.length,
      intervalLimbCap B (expressions.val[i]'hi) < Usize.max)
    (hlen : expressions.val.length < Usize.max) :
    policy_operator.check_cash_region_loop bounds expressions (alloc.vec.Vec.new _) 0#usize true
      ⦃ result => result.2 = true → RegionBounds result.1 values bounds expressions.val.length ⦄ := by
  unfold policy_operator.check_cash_region_loop
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec policy_interval.ScalarInterval × Std.Usize × Bool =>
      expressions.val.length - s.2.1.val)
    (inv := fun s => s.2.1.val ≤ expressions.val.length ∧
      (s.2.2 = true → RegionBounds s.1 values bounds s.2.1.val))
  · rintro ⟨out, index, valid⟩ ⟨hile, hout⟩
    dsimp only at *
    unfold policy_operator.check_cash_region_loop.body
    by_cases hlt : index < alloc.vec.Vec.len expressions
    · rw [ite_eq_left hlt]
      have hi : index.val < expressions.val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        have hprevious := hout rfl
        rw [alloc.vec.Vec.index_slice_index,
          eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec expressions index hi)]
        simp only [ok_bind]
        obtain ⟨hwf, hvalue⟩ := hmeaning index.val hi
        apply WP.spec_bind (expression_interval_spec _ bounds B hwf hbounds (hresources index.val hi))
        intro interval hinterval
        cases interval with
        | None =>
          simp only [ok_bind]
          apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
          intro next hnext
          have hnextv : next.val = index.val + 1 := by simpa using hnext
          rw [spec_ok]
          dsimp only
          exact ⟨⟨by omega, by simp⟩, by omega⟩
        | Some interval =>
          dsimp only at hinterval ⊢
          simp only [Aeneas.Std.bind_assoc]
          apply WP.spec_bind (q_is_negative_spec interval.lower hinterval.1.lower_wf)
          intro negative hnegative
          cases negative with
          | true =>
            simp only [↓reduceIte, ok_bind]
            apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
            intro next hnext
            have hnextv : next.val = index.val + 1 := by simpa using hnext
            rw [spec_ok]
            dsimp only
            exact ⟨⟨by omega, by simp⟩, by omega⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.bind_assoc, ok_bind]
            have hnonnegative : 0 ≤ absQ interval.lower := by
              have hn : ¬absQ interval.lower < 0 := by simpa using hnegative
              exact le_of_not_gt hn
            have hnew : 0 ≤ absQ interval.lower ∧ ∀ env, BoxContains bounds env →
                Between (absQ interval.lower) (absQ interval.upper) (values index.val env) :=
              ⟨hnonnegative, by intro env henv; simpa [Encloses, hvalue env] using hinterval.2 env henv⟩
            have hspace : out.val.length < Usize.max := by have := hprevious.1; omega
            apply WP.spec_bind (alloc.vec.Vec.push_spec out interval hspace)
            intro pushed hpushed
            apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
            intro next hnext
            have hnextv : next.val = index.val + 1 := by simpa using hnext
            rw [spec_ok]
            dsimp only
            refine ⟨⟨by omega, ?_⟩, by omega⟩
            intro _
            constructor
            · simp [hpushed, hprevious.1, hnextv]
            · intro j hj
              by_cases hjold : j < out.val.length
              · simpa [hpushed, List.getElem_append_left hjold] using hprevious.2 j hjold
              · have hjeq : j = out.val.length := by
                  rw [hpushed, List.length_append] at hj
                  simp only [List.length_singleton] at hj
                  omega
                subst j
                simpa [hpushed, List.getElem_append_right (le_refl out.val.length), hprevious.1]
                  using hnew
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = expressions.val.length := by
        have : ¬index.val < expressions.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      intro hvalid
      simpa [hend] using hout hvalid
  · simp [RegionBounds]

/-- This bound concerns only the source program's finite-machine representation. It imposes
no limit on economic state, event count, time or the values of the shared coordinates. -/
def RegionResources (path : policy_operator.SymbolicPath) (maintenance : List Expression) (B : Nat) : Prop :=
  ∀ index, index ≤ path.postings.val.length →
    match surplusProgram path maintenance index with
    | none => True
    | some expression => intervalLimbCap B expression < Usize.max

/-- Acceptance establishes nonnegative source cash-minus-maintenance throughout every
prefix for every valuation in the proof region. Rejection does not claim a negative witness. -/
theorem check_cash_region_spec (path : policy_operator.SymbolicPath) (hwf : PathWF path)
    (maintenance : Slice Expression) (hm : InputsWF maintenance.val)
    (bounds : Slice (opt.Opt policy_interval.ScalarInterval)) (B : Nat)
    (hbounds : BoundsRepresentation bounds B) (hresources : RegionResources path maintenance.val B)
    (hcap : path.postings.val.length + 1 < Usize.max) :
    policy_operator.check_cash_region path maintenance bounds ⦃ result =>
      match result with
      | .Established intervals => maintenance.val.length = path.postings.val.length + 1 ∧
          RegionBounds intervals (surplusValue path hwf maintenance hm) bounds (path.postings.val.length + 1)
      | .Rejected _ => True
      | .Refuted _ _ _ => False ⦄ := by
  unfold policy_operator.check_cash_region
  apply WP.spec_bind (cash_surpluses_spec path hwf maintenance hm hcap)
  intro result hresult
  cases result with
  | None => simp
  | Some expressions =>
    apply WP.spec_bind (check_cash_region_loop_spec expressions (surplusValue path hwf maintenance hm)
      bounds B hbounds (fun i hi => (hresult.2.2 i hi).1)
      (by
        intro i hi
        have hi' : i ≤ path.postings.val.length := by have := hresult.2.1; omega
        have hresource := hresources i hi'
        simpa [(hresult.2.2 i hi).2] using hresource)
      (by rw [hresult.2.1]; exact hcap))
    rintro ⟨intervals, valid⟩ hchecked
    cases valid with
    | false => simp
    | true =>
      have hfacts : maintenance.val.length = path.postings.val.length + 1 ∧
          RegionBounds intervals (surplusValue path hwf maintenance hm) bounds (path.postings.val.length + 1) :=
        ⟨hresult.1, by simpa [hresult.2.1] using hchecked rfl⟩
      simpa [Aeneas.Std.uncurry] using hfacts

def TransitionWF (transition : policy_operator.SymbolicTransition) : Prop :=
  ∀ path ∈ transition.coordinates.val, PathWF path

def successorValue (transition : policy_operator.SymbolicTransition) (hwf : TransitionWF transition)
    (index : Nat) (env : Std.Usize → ℚ) : ℚ :=
  if hi : index < transition.coordinates.val.length then
    let path := transition.coordinates.val[index]'hi
    prefixValue path (hwf _ (List.getElem_mem hi)) path.postings.val.length env
  else 0

def successorProgram (transition : policy_operator.SymbolicTransition) (index : Nat) : Option Expression :=
  transition.coordinates.val[index]?.bind fun path => prefixProgram path path.postings.val.length

def SuccessorsRepresent (expressions : alloc.vec.Vec Expression) (transition : policy_operator.SymbolicTransition)
    (hwf : TransitionWF transition) (count : Nat) : Prop :=
  expressions.val.length = count ∧ ∀ index, ∀ hi : index < expressions.val.length,
    Represents (expressions.val[index]'hi) (successorValue transition hwf index) ∧
      successorProgram transition index = some (expressions.val[index]'hi)

theorem successor_expressions_loop_spec (transition : policy_operator.SymbolicTransition)
    (hwf : TransitionWF transition) (hlen : transition.coordinates.val.length < Usize.max)
    (hpaths : ∀ path ∈ transition.coordinates.val, path.postings.val.length + 1 < Usize.max) :
    policy_operator.successor_expressions_loop transition (alloc.vec.Vec.new Expression) 0#usize true
      ⦃ result => result.2 = true → SuccessorsRepresent result.1 transition hwf transition.coordinates.val.length ⦄ := by
  unfold policy_operator.successor_expressions_loop
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec Expression × Std.Usize × Bool =>
      transition.coordinates.val.length - s.2.1.val)
    (inv := fun s => s.2.1.val ≤ transition.coordinates.val.length ∧
      (s.2.2 = true → SuccessorsRepresent s.1 transition hwf s.2.1.val))
  · rintro ⟨current, index, valid⟩ ⟨hile, hcurrent⟩
    dsimp only at *
    unfold policy_operator.successor_expressions_loop.body
    by_cases hlt : index < alloc.vec.Vec.len transition.coordinates
    · rw [ite_eq_left hlt]
      have hi : index.val < transition.coordinates.val.length := by
        simpa [alloc.vec.Vec.len] using hlt
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        have hprevious := hcurrent rfl
        rw [alloc.vec.Vec.index_slice_index,
          eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec transition.coordinates index hi)]
        simp only [ok_bind]
        apply WP.spec_bind (path_prefixes_spec _ (hwf _ (List.getElem_mem hi))
          (hpaths _ (List.getElem_mem hi)))
        intro result hresult
        cases result with
        | None =>
          simp only [ok_bind]
          apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
          intro next hnext
          have hnextv : next.val = index.val + 1 := by simpa using hnext
          rw [spec_ok]
          dsimp only
          exact ⟨⟨by omega, by simp⟩, by omega⟩
        | Some prefixes =>
          have hnonempty : ¬prefixes.length = 0 := by
            change prefixes.val.length ≠ 0
            rw [hresult.1]
            omega
          simp only [alloc.vec.Vec.is_empty, hnonempty, decide_false, ok_bind,
            Bool.false_eq_true, ↓reduceIte, Aeneas.Std.bind_assoc]
          apply WP.spec_bind (Usize.sub_spec (x := alloc.vec.Vec.len prefixes) (y := 1#usize)
            (by have := hresult.1; simp [alloc.vec.Vec.len]; omega))
          intro last hlast
          have hlastv : last.val = prefixes.val.length - 1 := by
            simpa [alloc.vec.Vec.len] using hlast.1
          have hlastpath : last.val = (transition.coordinates.val[index.val]'hi).postings.val.length := by
            rw [hlastv, hresult.1]
            omega
          have hlastbound : last.val < prefixes.val.length := by rw [hresult.1, hlastpath]; omega
          rw [alloc.vec.Vec.index_slice_index,
            eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec prefixes last hlastbound)]
          simp only [ok_bind, expression_clone_eq]
          have hmeaning : Represents (prefixes.val[last.val]'hlastbound)
              (successorValue transition hwf index.val) :=
            represents_congr _ _ _ (hresult.2 last.val hlastbound).1
              (by intro env; simp [successorValue, hi, hlastpath])
          have hprogram : successorProgram transition index.val =
              some (prefixes.val[last.val]'hlastbound) := by
            simpa [successorProgram, List.getElem?_eq_getElem hi, hlastpath]
              using (hresult.2 last.val hlastbound).2
          have hspace : current.val.length < Usize.max := by have := hprevious.1; omega
          apply WP.spec_bind (alloc.vec.Vec.push_spec current _ hspace)
          intro pushed hpushed
          apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
          intro next hnext
          have hnextv : next.val = index.val + 1 := by simpa using hnext
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro _
          constructor
          · simp [hpushed, hprevious.1, hnextv]
          · intro j hj
            by_cases hjold : j < current.val.length
            · simpa [hpushed, List.getElem_append_left hjold] using hprevious.2 j hjold
            · have hjeq : j = current.val.length := by
                rw [hpushed, List.length_append] at hj
                simp only [List.length_singleton] at hj
                omega
              subst j
              simpa [hpushed, List.getElem_append_right (le_refl current.val.length), hprevious.1]
                using And.intro hmeaning hprogram
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = transition.coordinates.val.length := by
        have : ¬index.val < transition.coordinates.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      intro hvalid
      simpa [hend] using hcurrent hvalid
  · simp [SuccessorsRepresent]

/-- All successor coordinates retain the same source environment, so shared fills, prices
and releases remain coupled. No product of independent successor intervals is introduced. -/
theorem successor_expressions_spec (transition : policy_operator.SymbolicTransition)
    (hwf : TransitionWF transition) (hlen : transition.coordinates.val.length < Usize.max)
    (hpaths : ∀ path ∈ transition.coordinates.val, path.postings.val.length + 1 < Usize.max) :
    policy_operator.successor_expressions transition ⦃ result =>
      match result with
      | .None => True
      | .Some expressions => SuccessorsRepresent expressions transition hwf transition.coordinates.val.length ⦄ := by
  unfold policy_operator.successor_expressions
  apply WP.spec_bind (successor_expressions_loop_spec transition hwf hlen hpaths)
  rintro ⟨expressions, valid⟩ hresult
  cases valid with
  | false => simp
  | true => simpa using hresult rfl

/-- Native-event invariance gives solvency along every finite prefix of a continuing
history. The event type and relation are open; the theorem chooses no event order or horizon. -/
theorem continuing_event_invariant {State Event : Type*}
    (invariant : State → Prop) (step : State → Event → State → Prop)
    (funded : State → Event → State → Prop)
    (preserves : ∀ state event successor, invariant state → step state event successor →
      invariant successor ∧ funded state event successor)
    (states : Nat → State) (events : Nat → Event)
    (initial : invariant (states 0)) (history : ∀ n, step (states n) (events n) (states (n + 1))) :
    (∀ n, invariant (states n)) ∧ ∀ n, funded (states n) (events n) (states (n + 1)) := by
  have hall : ∀ n, invariant (states n) := by
    intro n
    induction n with
    | zero => exact initial
    | succ n ih => exact (preserves _ _ _ ih (history n)).1
  exact ⟨hall, fun n => (preserves _ _ _ (hall n) (history n)).2⟩

end SemArb.Realization.PolicyOperator
