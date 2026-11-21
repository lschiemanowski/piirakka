import Tartlet.Proofs.Consistency
import Tartlet.Proofs.VerifiedOperations

/-!
# Rechecking read-back results

Rechecking a quoted term also records what its elaboration evaluates
to. Read-back agreement at the two types is the evidence used by a
subsequent normalization of the resubmitted expression.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics Tartlet.Implementation

def ReformedReadBackAt (context : SemanticContext n) (annotation : Term n)
    (level : Nat) (original revised : Value n) : Prop :=
  ∃ elaborated, FormsType context annotation.eraseLevels elaborated revised level ∧
    Conversion.TypesAgree original revised

def ReformedReadBack (context : SemanticContext n) (annotation : Term n)
    (original revised : Value n) : Prop :=
  ∃ level, ReformedReadBackAt context annotation level original revised

def RecheckedReadBack (context : SemanticContext n) (term : Term n)
    (original expected value : Value n) : Prop :=
  ∃ elaborated revised, Checks context term.eraseLevels expected elaborated ∧
    Evaluates context.values elaborated revised ∧ RelatedReadBack original expected value revised

/-- An annotated normal form resubmits once its annotation is formed
    and its body checks at the revised type. Paired read-back of the old
    and revised values gives the round trip. -/
theorem normalizationResubmits {context : SemanticContext n} {A B value : Value n}
    {annotation normal : Term n}
    (typeRead : ReadsType A annotation) (bodyRead : ReadsTerm A value normal)
    (formed : ReformedReadBack context annotation A B)
    (checked : RecheckedReadBack context normal A B value) :
    (∃ elaborated, Synthesizes context (Syntax.the annotation normal).eraseLevels elaborated B ∧
      Conversion.TypesAgree A B) ∧
    (∃ again, (normalize context (Syntax.the annotation normal).eraseLevels).Returns again ∧
      NormalEq (.the annotation normal) again) := by
  obtain ⟨_, annotationTerm, formation, typesAgree⟩ := formed
  obtain ⟨bodyTerm, _, typing, evaluated, valuesAgree⟩ := checked
  have synthesizes := Synthesizes.ann formation typing
  refine ⟨⟨_, synthesizes, typesAgree⟩, ?_⟩
  obtain ⟨_, _, beforeType, afterType, equalTypes⟩ := typesAgree
  obtain ⟨_, _, beforeBody, afterBody, equalBodies⟩ := valuesAgree
  cases typeRead.deterministic beforeType
  cases bodyRead.deterministic beforeBody
  exact ⟨_, normalize_complete (.annotated synthesizes (.the annotationTerm evaluated) afterType afterBody),
    NormalEq.the equalTypes equalBodies⟩

theorem DiagonalTypeComparison.typesAgreeAtIdentity {context : SemanticContext n} {A B : Value n}
    (comparison : DiagonalTypeComparison context context A B)
    (left : Value.Reevaluates context.values A A) (right : Value.Reevaluates context.values B B)
    (computed : ContextComputation context) :
    Conversion.TypesAgree A B := by
  obtain ⟨candidate, _, _⟩ := comparison computed computed left right
  exact candidate.typesAgree

theorem RecheckedReadBack.checked {context : SemanticContext n} {A value : Value n}
    (rechecked : RecheckedReadBack context normal A B value) :
    ∃ elaborated, Checks context normal.eraseLevels B elaborated := by
  obtain ⟨term, _, checked, _, _⟩ := rechecked
  exact ⟨term, checked⟩

theorem RecheckedReadBack.zero {context : SemanticContext n} :
    RecheckedReadBack context .zero .nat .nat .zero :=
  ⟨.zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, NormalEq.refl _⟩

theorem RecheckedReadBack.add1 {context : SemanticContext n} {value : Value n}
    (predecessor : RecheckedReadBack context term .nat .nat value) :
    RecheckedReadBack context (.add1 term) .nat .nat (.add1 value) := by
  obtain ⟨elaborated, revised, checked, evaluated, _, _, left, right, equal⟩ := predecessor
  exact ⟨.add1 elaborated, .add1 revised, .add1 checked, .add1 evaluated,
    _, _, .add1 left, .add1 right, equal⟩

theorem RecheckedReadBack.sole {context : SemanticContext n} {value : Value n} :
    RecheckedReadBack context .sole .trivial .trivial value :=
  ⟨.sole, .sole, .sole, .sole, _, _, .sole value, .sole .sole, NormalEq.refl _⟩

theorem RecheckedReadBack.quote {context : SemanticContext n} (symbol : String) :
    RecheckedReadBack context (.quote symbol) .atom .atom (.quote symbol) :=
  ⟨.quote symbol, .quote symbol, .quote symbol, .quote symbol, _, _, .quote symbol, .quote symbol, NormalEq.refl _⟩

theorem RecheckedReadBack.same {context : SemanticContext n} {A a b : Value n}
    (type : TrackedType context (.eq A a b)) (proof : StableOperand context (.eq A a b) .same)
    (computed : ContextComputation context) :
    RecheckedReadBack context .same (.eq A a b) (.eq A a b) .same := by
  obtain ⟨_, first, last⟩ := type.equalityParts
  obtain ⟨candidate, _, _, related⟩ := StableOperand.reflexiveEndpoints proof computed computed
    first.typeReplay last.typeReplay first.valueReplay last.valueReplay
  have agrees : Conversion.ValuesAgree A a b := candidate.reifyAtIdentity related
  exact ⟨.same, .same, .same agrees, .same, _, _, .same, .same, NormalEq.refl _⟩

theorem RecheckedReadBack.reflected {context : SemanticContext n} {A stored : Value n}
    (tracked : TrackedOperand context A (.neutral stored (.var slot)))
    (read : ReadsTerm A (.neutral stored (.var slot)) (.var slot))
    (computed : ContextComputation context) :
    RecheckedReadBack context (.var slot) A A (.neutral stored (.var slot)) := by
  obtain ⟨⟨spine, _, comparison⟩, _, replay, _⟩ := tracked.origin.neutralView
  have cast := comparison.typesAgreeAtIdentity replay.type tracked.typeReplay computed
  cases spine with
  | var found =>
    refine ⟨.var slot, .neutral _ (.var slot), .conv (.var slot) cast, ?_,
      _, _, read, read, NormalEq.refl _⟩
    rw [← found]
    exact .var slot

private theorem _root_.Tartlet.Semantics.ReadsTerm.rechecksNatural {context : SemanticContext n}
    (read : ReadsTerm .nat value normal) (closed : value.Closed) :
    RecheckedReadBack context normal .nat .nat value :=
  match read with
  | .zero => .zero
  | .add1 predecessor => .add1 (predecessor.rechecksNatural closed)
  | .neutral .. => False.elim closed
termination_by sizeOf normal

/-- The primitive result types whose read-back can be rechecked directly
    when the result is closed. -/
inductive ClosedPrimitiveType : Value n → Prop where
  | nat : ClosedPrimitiveType .nat
  | atom : ClosedPrimitiveType .atom
  | trivial : ClosedPrimitiveType .trivial

theorem _root_.Tartlet.Semantics.ReadsType.reformsClosedPrimitive {context : SemanticContext n}
    (read : ReadsType type annotation) (primitive : ClosedPrimitiveType type) :
    ReformedReadBack context annotation type type := by
  cases primitive <;> cases read
  · exact ⟨0, .nat, .type .nat .nat, Conversion.TypesAgree.refl .nat⟩
  · exact ⟨0, .atom, .type .atom .atom, Conversion.TypesAgree.refl .atom⟩
  · exact ⟨0, .trivial, .type .trivial .trivial, Conversion.TypesAgree.refl .trivial⟩

theorem _root_.Tartlet.Semantics.ReadsTerm.rechecksClosedPrimitive {context : SemanticContext n}
    (read : ReadsTerm type value normal) (primitive : ClosedPrimitiveType type) (closed : value.Closed) :
    RecheckedReadBack context normal type type value := by
  cases primitive with
  | nat => exact read.rechecksNatural closed
  | atom =>
    cases read with
    | quote symbol => exact .quote symbol
    | neutral => exact closed.elim
  | trivial =>
    cases read with
    | sole => exact .sole
    | neutral impossible _ => exact impossible.elim

theorem _root_.Tartlet.Semantics.NormalizesExpr.resubmitsClosedPrimitive {context : SemanticContext n}
    (normalized : NormalizesExpr context expression output)
    (typed : Synthesizes context expression term type)
    (primitive : ClosedPrimitiveType type) (closed : context.values.Closed) :
    (∃ elaborated, Synthesizes context output.eraseLevels elaborated type ∧ Conversion.TypesAgree type type) ∧
    (∃ again, (normalize context output.eraseLevels).Returns again ∧ NormalEq output again) := by
  cases normalized with
  | annotated synthesis evaluated typeRead valueRead =>
    obtain ⟨_, rfl⟩ := typed.deterministic synthesis
    exact normalizationResubmits typeRead valueRead (typeRead.reformsClosedPrimitive primitive)
      (valueRead.rechecksClosedPrimitive primitive (evaluated.closed closed))

/-- Program definitions preserve closedness, so every successful
    primitive normalization in a reachable session resubmits. -/
theorem primitiveNormalizationResubmitsInSession {state : Program.State n}
    (run : Program.Runs program .empty state outputs)
    (typing : Synthesizes state.context expression term type)
    (normalized : (normalize state.context expression).Returns output)
    (primitive : ClosedPrimitiveType type) :
    (∃ elaborated, Synthesizes state.context output.eraseLevels elaborated type ∧ Conversion.TypesAgree type type) ∧
    (∃ again, (normalize state.context output.eraseLevels).Returns again ∧ NormalEq output again) :=
  (normalize_sound normalized).resubmitsClosedPrimitive typing primitive (run.closedEnvironment trivial)

theorem _root_.Tartlet.Semantics.NormalizesExpr.rechecksElaboration {context : SemanticContext n}
    (normalized : NormalizesExpr context expression output)
    (typing : Synthesizes context expression term type) :
    NormalizesExpr context term.eraseLevels output := by
  cases normalized with
  | annotated synthesis evaluated typeRead valueRead =>
    obtain ⟨rfl, _⟩ := typing.deterministic synthesis
    exact .annotated synthesis.rechecksElaboration evaluated typeRead valueRead

end Tartlet.Proofs
