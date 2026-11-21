import Tartlet.Proofs.Renaming
import Tartlet.Semantics.ContextWellFormed

/-!
# Recovering a context prefix

An injective renaming preserves the identity of semantic values.
In particular, extending a context cannot make two distinct
prefixes equal.
-/

namespace Tartlet.Semantics

mutual
  theorem Value.rename_injective (ρ : Renaming n m) (injective : Function.Injective ρ)
      (left right : Value n) (same : left.rename ρ = right.rename ρ) : left = right := by
    cases left <;> cases right <;> simp [Value.rename] at same ⊢
    all_goals
      first
      | exact same
      | exact ⟨Value.rename_injective ρ injective _ _ same.1,
          Closure.rename_injective ρ injective _ _ same.2⟩
      | exact Closure.rename_injective ρ injective _ _ same
      | exact ⟨Value.rename_injective ρ injective _ _ same.1,
          Value.rename_injective ρ injective _ _ same.2⟩
      | exact Value.rename_injective ρ injective _ _ same
      | exact ⟨Value.rename_injective ρ injective _ _ same.1,
          Value.rename_injective ρ injective _ _ same.2.1,
          Value.rename_injective ρ injective _ _ same.2.2⟩
      | exact ⟨Value.rename_injective ρ injective _ _ same.1,
          Neutral.rename_injective ρ injective _ _ same.2⟩
  termination_by structural left

  theorem Closure.rename_injective (ρ : Renaming n m) (injective : Function.Injective ρ)
      (left right : Closure n) (same : left.rename ρ = right.rename ρ) : left = right := by
    cases left with
    | «syntax» first body =>
      cases right with
      | «syntax» second revised =>
        simp only [Closure.rename, Closure.syntax.injEq] at same
        obtain ⟨rfl, eq, rfl⟩ := same
        cases Environment.rename_injective ρ injective first second (eq_of_heq eq)
        rfl
  termination_by structural left

  theorem Environment.rename_injective (ρ : Renaming n m) (injective : Function.Injective ρ)
      (left right : Environment n slots) (same : left.rename ρ = right.rename ρ) : left = right := by
    cases left with
    | empty => cases right; rfl
    | extend first a =>
      cases right with
      | extend second b =>
        obtain ⟨prior, value⟩ := Environment.extend.inj same
        cases Environment.rename_injective ρ injective first second prior
        cases Value.rename_injective ρ injective a b value
        rfl
  termination_by structural left

  theorem Neutral.rename_injective (ρ : Renaming n m) (injective : Function.Injective ρ)
      (left right : Neutral n) (same : left.rename ρ = right.rename ρ) : left = right := by
    cases left <;> cases right <;> simp [Neutral.rename] at same ⊢
    all_goals
      first
      | exact injective same
      | exact Neutral.rename_injective ρ injective _ _ same
      | exact ⟨Neutral.rename_injective ρ injective _ _ same.1,
          TypedValue.rename_injective ρ injective _ _ same.2⟩
      | exact ⟨Neutral.rename_injective ρ injective _ _ same.1,
          TypedValue.rename_injective ρ injective _ _ same.2.1,
          TypedValue.rename_injective ρ injective _ _ same.2.2.1,
          TypedValue.rename_injective ρ injective _ _ same.2.2.2.1, same.2.2.2.2⟩
      | exact ⟨Neutral.rename_injective ρ injective _ _ same.1,
          TypedValue.rename_injective ρ injective _ _ same.2.1,
          TypedValue.rename_injective ρ injective _ _ same.2.2.1, same.2.2.2⟩
      | exact ⟨Neutral.rename_injective ρ injective _ _ same.1,
          TypedValue.rename_injective ρ injective _ _ same.2.1, same.2.2⟩
  termination_by structural left

  theorem TypedValue.rename_injective (ρ : Renaming n m) (injective : Function.Injective ρ)
      (left right : TypedValue n) (same : left.rename ρ = right.rename ρ) : left = right := by
    cases left with
    | mk A a =>
      cases right with
      | mk B b =>
        obtain ⟨types, values⟩ := TypedValue.mk.inj same
        cases Value.rename_injective ρ injective A B types
        cases Value.rename_injective ρ injective a b values
        rfl
  termination_by structural left
end

private theorem SemanticContext.eq_of_extended {first second : SemanticContext n}
    {A B v w : Value (n + 1)}
    (types : first.types.weaken.extend A = second.types.weaken.extend B)
    (values : first.values.weaken.extend v = second.values.weaken.extend w) :
    first = second := by
  have sameTypes : first.types = second.types :=
    Environment.rename_injective Fin.succ (by intro _ _ eq; exact Fin.succ_inj.mp eq)
      _ _ (Environment.extend.inj types).1
  have sameValues : first.values = second.values :=
    Environment.rename_injective Fin.succ (by intro _ _ eq; exact Fin.succ_inj.mp eq)
      _ _ (Environment.extend.inj values).1
  cases first
  cases second
  cases sameTypes
  cases sameValues
  rfl

/-- Removing the final slot of a well-formed extension recovers the
    earlier well-formed context. -/
theorem SemanticContext.WellFormed.beforeExtension {prior : SemanticContext n}
    {extended : SemanticContext (n + 1)} {A value : Value (n + 1)}
    (wellFormed : extended.WellFormed)
    (types : extended.types = prior.types.weaken.extend A)
    (values : extended.values = prior.values.weaken.extend value) : prior.WellFormed := by
  cases wellFormed with
  | bind earlier _ | defineChecked earlier _ _ _ | define earlier _ _ =>
    cases SemanticContext.eq_of_extended types values
    exact earlier

end Tartlet.Semantics
