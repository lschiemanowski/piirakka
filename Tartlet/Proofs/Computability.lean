import Tartlet.Proofs.Correctness
import Tartlet.Proofs.TypeValidity

/-!
# Semantic totality needed by the executable core

These obligations quantify over typing and validity derivations. They
provide evaluation, read-back, and the computations that the checker
performs to obtain the type of a subexpression.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics Tartlet.Implementation

structure TypedComputability : Prop where
  evaluates : ∀ {n} {context : SemanticContext n} {expression term type},
    context.WellFormed → ValidType context type →
    (Checks context expression type term ∨ Synthesizes context expression term type) →
    ∃ value, Evaluates context.values term value
  readsType : ∀ {n} {context : SemanticContext n} {type},
    context.WellFormed → ValidType context type → ∃ term, ReadsType type term
  readsTerm : ∀ {n} {context : SemanticContext n} {type value},
    context.WellFormed → ValidType context type → Denotes context type value →
    ∃ term, ReadsTerm type value term
  piApplication : ∀ {n} {context : SemanticContext n} {domain codomain argument},
    context.WellFormed → ValidType context (.pi domain codomain) → Denotes context domain argument →
    ∃ result, AppliesClosure codomain argument result
  sigmaApplication : ∀ {n} {context : SemanticContext n} {domain codomain argument},
    context.WellFormed → ValidType context (.sigma domain codomain) → Denotes context domain argument →
    ∃ result, AppliesClosure codomain argument result
  familyApplication : ∀ {n} {context : SemanticContext n} {expression domain term motive level argument},
    context.WellFormed → ValidType context domain → FormsFamily context expression domain term motive level →
    Denotes context domain argument → ∃ result, Applies motive argument result

/-- A synthesizing expression can be evaluated and its type and value can
    both be read back once the typed semantic operations are total. -/
theorem normalizationTotal_of_typedComputability
    (validity : SynthesisTypeValidity) (computability : TypedComputability) : NormalizationTotal := by
  intro n context expression term type wf typing
  have valid := validity wf typing
  obtain ⟨value, evaluated⟩ := computability.evaluates wf valid (.inr typing)
  obtain ⟨typeTerm, typeRead⟩ := computability.readsType wf valid
  obtain ⟨valueTerm, valueRead⟩ := computability.readsTerm wf valid (.synthesized typing evaluated)
  exact ⟨.the typeTerm valueTerm, normalize_complete (.annotated typing evaluated typeRead valueRead)⟩

end Tartlet.Proofs
