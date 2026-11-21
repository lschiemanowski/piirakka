import Tartlet.Semantics.Evaluation
import Tartlet.Semantics.Weakening

namespace Tartlet.Semantics

/-- Lifting commutes with composition because both liftings preserve the
    newly bound slot and act on old slots through their successors. -/
theorem Renaming.lift_comp (first : Renaming n m) (second : Renaming m k) :
    Renaming.lift (second ∘ first) = second.lift ∘ first.lift := by
  funext slot
  refine Fin.cases rfl (fun _ => rfl) slot

theorem Renaming.lift_succ (rename : Renaming n m) :
    rename.lift ∘ Fin.succ = Fin.succ ∘ rename := by
  funext slot
  rfl

theorem Renaming.lift_injective {ρ : Renaming n m} (injective : Function.Injective ρ) :
    Function.Injective ρ.lift := by
  intro first second
  refine Fin.cases ?_ (fun i => ?_) first
  · exact Fin.cases (fun _ => rfl) (fun j same => (Fin.succ_ne_zero (ρ j) same.symm).elim) second
  · refine Fin.cases ?_ (fun j same => ?_) second
    · exact fun same => (Fin.succ_ne_zero (ρ i) same).elim
    · exact congrArg Fin.succ (injective (Fin.succ_inj.mp same))

theorem Syntax.rename_injective {ρ : Renaming n m} (injective : Function.Injective ρ) :
    Function.Injective (Syntax.rename (Level := Level) ρ) := by
  intro first second same
  induction first generalizing m <;> cases second <;> simp [Syntax.rename] at same ⊢
  all_goals
    try (repeat' first | exact same | exact injective same | constructor)
    all_goals
      first
      | solve_by_elim [Renaming.lift_injective, And.left, And.right]
      | have component := same.2.2.1
        solve_by_elim
      | have component := same.2.2.2.1
        solve_by_elim

theorem Syntax.eraseLevels_rename (term : Term n) (rename : Renaming n m) :
    (term.rename rename).eraseLevels = term.eraseLevels.rename rename := by
  induction term generalizing m <;> simp [Syntax.rename, Syntax.eraseLevels, *]

theorem Environment.lookup_rename (env : Environment n m) (rename : Renaming n k) (slot : Fin m) :
    (env.rename rename).lookup slot = (env.lookup slot).rename rename := by
  cases env with
  | empty => exact Fin.elim0 slot
  | extend prior _ =>
    refine Fin.cases rfl (fun index => ?_) slot
    exact lookup_rename prior rename index
termination_by structural env

mutual
  theorem Value.rename_comp (value : Value n) (first : Renaming n m) (second : Renaming m k) :
      (value.rename first).rename second = value.rename (second ∘ first) := by
    cases value <;> simp only [Value.rename, Value.rename_comp, Closure.rename_comp, Neutral.rename_comp]
  termination_by structural value

  theorem Closure.rename_comp (closure : Closure n) (first : Renaming n m) (second : Renaming m k) :
      (closure.rename first).rename second = closure.rename (second ∘ first) := by
    cases closure <;> simp only [Closure.rename, Environment.rename_comp]
  termination_by structural closure

  theorem Environment.rename_comp (env : Environment n slots) (first : Renaming n m) (second : Renaming m k) :
      (env.rename first).rename second = env.rename (second ∘ first) := by
    cases env <;> simp only [Environment.rename, Environment.rename_comp, Value.rename_comp]
  termination_by structural env

  theorem Neutral.rename_comp (neutral : Neutral n) (first : Renaming n m) (second : Renaming m k) :
      (neutral.rename first).rename second = neutral.rename (second ∘ first) := by
    cases neutral <;> simp only [Neutral.rename, Function.comp_apply, Neutral.rename_comp, TypedValue.rename_comp]
  termination_by structural neutral

  theorem TypedValue.rename_comp (operand : TypedValue n) (first : Renaming n m) (second : Renaming m k) :
      (operand.rename first).rename second = operand.rename (second ∘ first) := by
    cases operand <;> simp only [TypedValue.rename, Value.rename_comp]
  termination_by structural operand
end

mutual
  theorem Value.rename_id (value : Value n) : value.rename id = value := by
    cases value <;> simp only [Value.rename, Value.rename_id, Closure.rename_id, Neutral.rename_id]
  termination_by structural value

  theorem Closure.rename_id (closure : Closure n) : closure.rename id = closure := by
    cases closure <;> simp only [Closure.rename, Environment.rename_id]
  termination_by structural closure

  theorem Environment.rename_id (env : Environment n slots) : env.rename id = env := by
    cases env <;> simp only [Environment.rename, Environment.rename_id, Value.rename_id]
  termination_by structural env

  theorem Neutral.rename_id (neutral : Neutral n) : neutral.rename id = neutral := by
    cases neutral <;> simp only [Neutral.rename, id_eq, Neutral.rename_id, TypedValue.rename_id]
  termination_by structural neutral

  theorem TypedValue.rename_id (operand : TypedValue n) : operand.rename id = operand := by
    cases operand <;> simp only [TypedValue.rename, Value.rename_id]
  termination_by structural operand
end

theorem Value.weaken_rename (value : Value n) (rename : Renaming n m) :
    value.weaken.rename rename.lift = (value.rename rename).weaken := by
  simp only [Value.weaken, Value.rename_comp, Renaming.lift_succ]

theorem Closure.weaken_rename (closure : Closure n) (rename : Renaming n m) :
    closure.weaken.rename rename.lift = (closure.rename rename).weaken := by
  simp only [Closure.weaken, Closure.rename_comp, Renaming.lift_succ]

theorem Environment.weaken_rename (env : Environment n slots) (rename : Renaming n m) :
    env.weaken.rename rename.lift = (env.rename rename).weaken := by
  simp only [Environment.weaken, Environment.rename_comp, Renaming.lift_succ]

theorem Value.freshNeutral_rename (type : Value n) (rename : Renaming n m) :
    type.freshNeutral.rename rename.lift = (type.rename rename).freshNeutral := by
  simp only [Value.freshNeutral, Value.rename, Value.weaken_rename, Neutral.rename]
  rfl

theorem Closure.constant_rename (value : Value n) (rename : Renaming n m) :
    (Closure.constant value).rename rename = Closure.constant (value.rename rename) := rfl

theorem indNatStepType_rename (motive : Value n) (rename : Renaming n m) :
    (indNatStepType motive).rename rename = indNatStepType (motive.rename rename) := rfl

theorem TypedValue.rename_type (operand : TypedValue n) (rename : Renaming n m) :
    (operand.rename rename).type = operand.type.rename rename := by
  cases operand
  rfl

theorem TypedValue.rename_value (operand : TypedValue n) (rename : Renaming n m) :
    (operand.rename rename).value = operand.value.rename rename := by
  cases operand
  rfl

end Tartlet.Semantics
