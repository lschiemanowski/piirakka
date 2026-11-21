import Tartlet.Proofs.ContextComputation

/-!
# Origins of saved lexical values

The evaluator retrieves a saved value by its lexical index. Its origin
is indexed by the type of that slot replayed in the saved environment.
Opening a closure adds the origin of the actual argument to the saved
origins, preserving the evidence for all earlier slots.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

def OriginEnvironment {n slots : Nat} (origin : Value n → Value n → Prop)
    (source : SemanticContext slots) (capture : Environment n slots) : Prop :=
  ∀ {slot type}, Value.Reevaluates capture (source.types.lookup slot) type →
    origin type (capture.lookup slot)

theorem OriginEnvironment.empty {origin : Value n → Value n → Prop} :
    OriginEnvironment origin .empty .empty := by
  intro slot
  exact Fin.elim0 slot

private theorem OriginEnvironment.extend {origin : Value n → Value n → Prop}
    {source : SemanticContext slots} {extended : SemanticContext (slots + 1)}
    {capture : Environment n slots} {domain : Value slots}
    (captured : OriginEnvironment origin source capture)
    (types : extended.types = source.types.weaken.extend domain.weaken)
    (domainReplayed : Value.Reevaluates capture domain type) (argument : origin type value) :
    OriginEnvironment origin extended (capture.extend value) := by
  intro slot
  refine Fin.cases ?_ (fun earlier => ?_) slot
  · intro run
    simp only [types, Environment.lookup, Fin.cases_zero] at run ⊢
    cases run.deterministic (domainReplayed.underExtension value)
    exact argument
  · intro run
    simp only [types, Environment.lookup, Fin.cases_succ, Environment.weaken, Environment.lookup_rename] at run ⊢
    exact captured (Value.Reevaluates.pullback _ Fin.succ (fun _ => rfl) run)

theorem OriginEnvironment.bind {origin : Value n → Value n → Prop}
    {source : SemanticContext slots} {capture : Environment n slots} {domain : Value slots}
    (captured : OriginEnvironment origin source capture)
    (domainReplayed : Value.Reevaluates capture domain type) (argument : origin type value) :
    OriginEnvironment origin (source.bind domain) (capture.extend value) :=
  captured.extend rfl domainReplayed argument

theorem OriginEnvironment.define {origin : Value n → Value n → Prop}
    {source : SemanticContext slots} {capture : Environment n slots} {domain : Value slots}
    (captured : OriginEnvironment origin source capture)
    (domainReplayed : Value.Reevaluates capture domain type) (definition : origin type value) :
    OriginEnvironment origin (source.define domain sourceValue) (capture.extend value) :=
  captured.extend rfl domainReplayed definition

theorem OriginEnvironment.identity {context : SemanticContext n} {origin : Value n → Value n → Prop}
    (wellFormed : context.WellFormed)
    (atSlot : ∀ slot, origin (context.types.lookup slot) (context.values.lookup slot)) :
    OriginEnvironment origin context context.values := by
  intro slot _ replay
  cases replay.deterministic (wellFormed.replays.2.lookup slot)
  exact atSlot slot

end Tartlet.Proofs
