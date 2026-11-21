import Tartlet.Proofs.SpineOrigins
import Tartlet.Semantics.ContextWellFormed

/-!
# Origins of reflected variables

The slot of a reflected variable stores the same type as the neutral.
Weakening preserves this invariant for earlier slots. A definition's
value cannot mention its own fresh slot.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

private def ReflectedTypes (context : SemanticContext n) : Prop :=
  ∀ (slot : Fin n) {stored : Value n},
    context.values.lookup slot = .neutral stored (.var slot) →
    context.types.lookup slot = stored

private theorem ReflectedTypes.extend {context : SemanticContext n} {extended : SemanticContext (n + 1)}
    {addedType : Value n} {addedValue : Value (n + 1)} (prior : ReflectedTypes context)
    (types : extended.types = context.types.weaken.extend addedType.weaken)
    (values : extended.values = context.values.weaken.extend addedValue)
    (newest : ∀ {stored}, addedValue = .neutral stored (.var 0) → addedType.weaken = stored) :
    ReflectedTypes extended := by
  intro slot
  refine Fin.cases ?_ (fun slot => ?_) slot
  · intro found
    have same := newest (by simpa only [values, Environment.lookup, Fin.cases_zero] using found)
    simpa only [types, Environment.lookup, Fin.cases_zero] using same
  · intro found
    rename_i stored
    have shifted : (context.values.lookup slot).weaken = .neutral stored (.var slot.succ) := by
      simpa only [values, Environment.lookup, Fin.cases_succ, Environment.weaken, Environment.lookup_rename,
        Value.weaken] using found
    obtain ⟨annotation, looked⟩ := Value.reflected_of_weaken shifted
    have type := prior slot looked
    rw [looked] at shifted
    have tags : annotation.weaken = stored := (Value.neutral.inj shifted).1
    simpa only [types, Environment.lookup, Fin.cases_succ, Environment.weaken, Environment.lookup_rename,
      ← type, Value.weaken] using tags

private theorem Value.weaken_ne_reflected_zero {value : Value n} {stored : Value (n + 1)} :
    value.weaken ≠ .neutral stored (.var 0) := by
  intro same
  cases value <;> try cases same
  case neutral type head => cases head <;> cases same

theorem _root_.Tartlet.Semantics.SemanticContext.WellFormed.reflectedType {context : SemanticContext n}
    (wf : context.WellFormed) (slot : Fin n)
    (lookup : context.values.lookup slot = .neutral stored (.var slot)) :
    context.types.lookup slot = stored := by
  have reflected : ReflectedTypes context := by
    clear lookup slot stored
    induction wf with
    | empty => intro slot; exact Fin.elim0 slot
    | bind _ _ ih =>
      exact ReflectedTypes.extend ih rfl rfl (fun eq => (Value.neutral.inj eq).1)
    | defineChecked _ _ _ _ ih =>
      exact ReflectedTypes.extend ih rfl rfl (fun eq => (Value.weaken_ne_reflected_zero eq).elim)
    | define _ _ _ ih =>
      exact ReflectedTypes.extend ih rfl rfl (fun eq => (Value.weaken_ne_reflected_zero eq).elim)
  exact reflected slot lookup

theorem SpineOrigin.of_reflected {context : SemanticContext n} {slot : Fin n}
    (wf : context.WellFormed)
    (lookup : context.values.lookup slot = .neutral stored (.var slot)) :
    SpineOrigin context stored (.var slot) := by
  cases wf.reflectedType slot lookup
  exact .var lookup

end Tartlet.Proofs
