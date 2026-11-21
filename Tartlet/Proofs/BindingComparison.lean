import Tartlet.Proofs.DiagonalComparison

/-!
# Comparing reflected variables

When two source contexts interpret a common slot as a fresh neutral,
its declared types can be compared. Opening comparable binders extends
that comparison to the fresh slot and preserves all earlier slots.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

def BindingComparison (source target : SemanticContext n) : Prop :=
  ∀ (slot : Fin n) {left right : Value n},
    source.values.lookup slot = .neutral left (.var slot) →
    target.values.lookup slot = .neutral right (.var slot) →
    DiagonalTypeComparison source target (source.types.lookup slot) (target.types.lookup slot)

theorem BindingComparison.refl {context : SemanticContext n} : BindingComparison context context := by
  intro slot _ _ _ _ _ _ _ _ _ _ sub revised left right
  have stable : StableType context (context.types.lookup slot) := fun substitution => (substitution.lookup slot).type
  exact DiagonalTypeComparison.identical stable sub revised left right

theorem Value.reflected_of_weaken {value : Value n} {stored : Value (n + 1)} {slot : Fin n}
    (weakened : value.weaken = .neutral stored (.var slot.succ)) :
    ∃ annotation, value = .neutral annotation (.var slot) := by
  cases value <;> try cases weakened
  case neutral type head =>
    cases head <;> try cases weakened
    case var index =>
      obtain ⟨_, eq⟩ := Value.neutral.inj weakened
      have same := Fin.succ_inj.mp (Neutral.var.inj eq)
      cases same
      exact ⟨type, rfl⟩

theorem DiagonalTypeComparison.weakenBinding {source target : SemanticContext n}
    {A B L R : Value n} (types : DiagonalTypeComparison source target A B) :
    DiagonalTypeComparison (source.bind L) (target.bind R) A.weaken B.weaken := by
  intro _ s leftEnv rightEnv _ _ sub revised left right
  cases s with
  | extend =>
    cases leftEnv with
    | extend =>
      cases rightEnv with
      | extend =>
        exact types sub.beforeBind revised.beforeBind
          (left.pullback A Fin.succ (fun _ => rfl)) (right.pullback B Fin.succ (fun _ => rfl))

theorem BindingComparison.bind {source target : SemanticContext n} {A B : Value n}
    (bindings : BindingComparison source target) (domains : DiagonalTypeComparison source target A B) :
    BindingComparison (source.bind A) (target.bind B) := by
  intro slot
  refine Fin.cases ?_ (fun prior => ?_) slot
  · intro _ _ _ _ _ _ _ _ sub revised left right
    exact DiagonalTypeComparison.weakenBinding (L := A) (R := B) domains sub revised left right
  · intro left right
    rename_i storedL storedR
    have leftOld : (source.values.lookup prior).weaken = .neutral storedL (.var prior.succ) := by
      simpa only [SemanticContext.bind, Environment.lookup, Fin.cases_succ, Environment.weaken,
        Environment.lookup_rename, Value.weaken] using left
    have rightOld : (target.values.lookup prior).weaken = .neutral storedR (.var prior.succ) := by
      simpa only [SemanticContext.bind, Environment.lookup, Fin.cases_succ, Environment.weaken,
        Environment.lookup_rename, Value.weaken] using right
    obtain ⟨_, oldL⟩ := Value.reflected_of_weaken leftOld
    obtain ⟨_, oldR⟩ := Value.reflected_of_weaken rightOld
    intro _ _ _ _ _ _ sub revised typeL typeR
    have compare : DiagonalTypeComparison (source.bind A) (target.bind B)
        (source.types.lookup prior).weaken (target.types.lookup prior).weaken :=
      DiagonalTypeComparison.weakenBinding (bindings prior oldL oldR)
    apply compare sub revised
    · simpa only [SemanticContext.bind, Environment.lookup, Fin.cases_succ, Environment.weaken,
        Environment.lookup_rename, Value.weaken] using typeL
    · simpa only [SemanticContext.bind, Environment.lookup, Fin.cases_succ, Environment.weaken,
        Environment.lookup_rename, Value.weaken] using typeR

end Tartlet.Proofs
