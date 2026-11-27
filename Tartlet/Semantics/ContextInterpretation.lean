import Tartlet.Semantics.Context
import Tartlet.Semantics.Evaluation
import Tartlet.Semantics.Weakening

/-!
# Context interpretation

Each declaration contributes a type and a value at the same lexical slot.
Typing can look up the declared type, and evaluation of a variable looks
up the corresponding value. The rules interpret the telescope in order,
evaluating each entry in the environment of the preceding entries.

Spec references use the labels in `docs/language-spec.tex`,
relative to the project root.
-/

namespace Tartlet.Semantics

/-- The semantic types and values at each of a context's `n` slots. -/
-- ANCHOR: SemanticContext
structure SemanticContext (n : Nat) where
  types : Environment n n
  values : Environment n n
-- ANCHOR_END: SemanticContext

def SemanticContext.empty : SemanticContext 0 := ⟨.empty, .empty⟩

/-- Extend the scope with a fresh neutral of the declared type. Slot `0`
    holds the new binding, and weakening shifts all earlier references. -/
-- ANCHOR: SemanticContext.bind
def SemanticContext.bind (context : SemanticContext n) (type : Value n) :
    SemanticContext (n + 1) where
  types := context.types.weaken.extend type.weaken
  values := context.values.weaken.extend type.freshNeutral
-- ANCHOR_END: SemanticContext.bind

/-- Save the definition's type and value at slot `0`, weakening both into
    the extended scope along with the earlier entries. -/
-- ANCHOR: SemanticContext.define
def SemanticContext.define
    (context : SemanticContext n) (type value : Value n) :
    SemanticContext (n + 1) where
  types := context.types.weaken.extend type.weaken
  values := context.values.weaken.extend value.weaken
-- ANCHOR_END: SemanticContext.define

/-- `Context.Interprets context interpreted` says that `interpreted` gives
    the semantic types and values of the elaborated declarations. -/
inductive Context.Interprets : {n : Nat} → Context n → SemanticContext n → Prop where
  /-- A context with zero declarations has empty type and value environments.
      See the ordered context in `def-context`. -/
  | empty : Interprets .empty .empty
  /-- For a local declaration `x : A`, interpret the preceding context and
      evaluate `A` there. `typeEval` gives the semantic domain `T`. The
      conclusion extends the interpretation with a fresh neutral of type `T`
      in the enlarged scope. See `def-context` and `evaluation-and-computation`. -/
  | bind
      (priorInterprets : Interprets prior interpreted)
      (typeEval : Evaluates interpreted.values type typeValue) :
      Interprets (.bind prior type) (interpreted.bind typeValue)
  /-- For a transparent definition `x : A := t`, evaluate the type `A`
      and body `t` in the interpretation of the preceding context. The
      conclusion saves both results, so looking up `x` yields the evaluated
      body. See `def-context`, `eq-computation`, and
      `programs-and-observable-results`. -/
  | define
      (priorInterprets : Interprets prior interpreted)
      (typeEval : Evaluates interpreted.values type typeValue)
      (bodyEval : Evaluates interpreted.values body bodyValue) :
      Interprets (.define prior type body) (interpreted.define typeValue bodyValue)

end Tartlet.Semantics
