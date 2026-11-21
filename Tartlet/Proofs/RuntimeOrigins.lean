import Tartlet.Proofs.CapturedOrigins
import Tartlet.Proofs.QuoteOrigins
import Tartlet.Proofs.ReflectedOrigins
import Tartlet.Proofs.StableCapture

/-!
# Typing origins of evaluated values

Closures retain the typing of their bodies in their source context and
the origins of each saved value. A blocked computation retains the
origins of its stored operands. Conversion changes the expected type
with which read-back is called, while the original stored annotations
and the source of the computation are retained.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

inductive LambdaOrigin {n : Nat} (context : SemanticContext n)
    (origin : Value n → Value n → Prop) : Value n → Closure n → Prop where
  | checked {source : SemanticContext slots} {saved : Environment n slots}
      (capture : StableCapture source context saved)
      (fixed : Environment.Reevaluates context.values saved saved)
      (origins : OriginEnvironment origin source saved)
      (expected : StableType source (.pi A C))
      (typeReplay : Value.Reevaluates saved (.pi A C) (.pi domain codomain))
      (opened : AppliesClosure C.weaken A.freshNeutral bodyType)
      (body : Checks (source.bind A) expression bodyType term)
      (comparisons : LocalComparisons (.check body)) :
      LambdaOrigin context origin (.pi domain codomain) (.syntax saved term)

inductive CodeFamilyOrigin {n : Nat} (context : SemanticContext n)
    (origin : Value n → Value n → Prop) : Value n → Closure n → Nat → Prop where
  | formed {source : SemanticContext slots} {saved : Environment n slots}
      (capture : StableCapture source context saved)
      (fixed : Environment.Reevaluates context.values saved saved)
      (origins : OriginEnvironment origin source saved)
      (domain : StableType source A) (domainReplay : Value.Reevaluates saved A D)
      (body : FormsType (source.bind A) expression bodyTerm bodyType level)
      (comparisons : LocalComparisons (.formation body)) :
      CodeFamilyOrigin context origin D (.syntax saved bodyTerm) level
  | universe (level : Nat) :
      CodeFamilyOrigin context origin A (.constant (.universe level)) (level + 1)
  | inductionStep (motive : StableOperand context (.pi .nat (.constant (.universe level))) F)
      (motiveOrigin : origin (.pi .nat (.constant (.universe level))) F) :
      CodeFamilyOrigin context origin .nat
        (.syntax (.extend .empty F) (.pi (.app (.var 1) (.var 0)) (.app (.var 2) (.add1 (.var 1))))) level
  | inductionHypothesis (motive : StableOperand context (.pi .nat (.constant (.universe level))) F)
      (motiveOrigin : origin (.pi .nat (.constant (.universe level))) F)
      (predecessor : StableOperand context .nat k) (predecessorOrigin : origin .nat k)
      (atPredecessor : Applies F k A) :
      CodeFamilyOrigin context origin A
        (.syntax (.extend (.extend .empty F) k) (.app (.var 2) (.add1 (.var 1)))) level

inductive TerminalOrigin : Value n → Value n → Prop where
  | nat : TerminalOrigin (.universe 0) .nat
  | atom : TerminalOrigin (.universe 0) .atom
  | trivial : TerminalOrigin (.universe 0) .trivial
  | absurd : TerminalOrigin (.universe 0) .absurd
  | universe (level : Nat) : TerminalOrigin (.universe (level + 1)) (.universe level)
  | zero : TerminalOrigin .nat .zero
  | sole : TerminalOrigin .trivial .sole
  | quote (symbol : String) : TerminalOrigin .atom (.quote symbol)

structure OperandReplay (context : SemanticContext n) (type value : Value n) : Prop where
  type : Value.Reevaluates context.values type type
  value : Value.Reevaluates context.values value value

mutual
  inductive RuntimeOrigin (context : SemanticContext n) : Value n → Value n → Prop where
    | terminal : TerminalOrigin type value → RuntimeOrigin context type value
    | piCode (domain : StableOperand context (.universe i) A)
        (domainOrigin : RuntimeOrigin context (.universe i) A)
        (family : CodeFamilyOrigin context (RuntimeOrigin context) A C j) :
        RuntimeOrigin context (.universe (max i j)) (.pi A C)
    | sigmaCode (domain : StableOperand context (.universe i) A)
        (domainOrigin : RuntimeOrigin context (.universe i) A)
        (family : CodeFamilyOrigin context (RuntimeOrigin context) A C j) :
        RuntimeOrigin context (.universe (max i j)) (.sigma A C)
    | equalityCode (carrier : StableOperand context (.universe i) A)
        (carrierOrigin : RuntimeOrigin context (.universe i) A)
        (left : RuntimeOrigin context A a) (right : RuntimeOrigin context A b) :
        RuntimeOrigin context (.universe i) (.eq A a b)
    | neutral (spine : SpineOrigin context type head)
        (stable : StableOperand context type (.neutral type head))
        (replay : OperandReplay context type (.neutral type head))
        (operands : RuntimeSpine context head) :
        RuntimeOrigin context type (.neutral type head)
    | lambda (body : LambdaOrigin context (RuntimeOrigin context) (.pi A C) closure) :
        RuntimeOrigin context (.pi A C) (.lam closure)
    | pair (stable : StableType context (.sigma A C)) (atFirst : AppliesClosure C a B)
        (first : RuntimeOrigin context A a) (second : RuntimeOrigin context B b) :
        RuntimeOrigin context (.sigma A C) (.pair a b)
    | successor (predecessor : RuntimeOrigin context .nat k) :
        RuntimeOrigin context .nat (.add1 k)
    | same (endpoints : DiagonalValueComparison context context A A a b) :
        RuntimeOrigin context (.eq A a b) .same
    | converted (origin : RuntimeOrigin context A v)
        (actual : StableType context A) (expected : StableType context B)
        (comparison : DiagonalTypeComparison context context A B) :
        RuntimeOrigin context B v

  inductive RuntimeSpine (context : SemanticContext n) : Neutral n → Prop where
    | var : RuntimeSpine context (.var slot)
    | app (head : RuntimeSpine context function) (argument : RuntimeOrigin context A a)
        (replay : OperandReplay context A a) :
        RuntimeSpine context (.app function ⟨A, a⟩)
    | car (head : RuntimeSpine context pair) : RuntimeSpine context (.car pair)
    | cdr (head : RuntimeSpine context pair) : RuntimeSpine context (.cdr pair)
    | indAbsurd (head : RuntimeSpine context target) (code : RuntimeOrigin context (.universe level) A)
        (replay : OperandReplay context (.universe level) A) :
        RuntimeSpine context (.indAbsurd target ⟨.universe level, A⟩ level)
    | indNat (head : RuntimeSpine context target)
        (motive : RuntimeOrigin context (.pi .nat (.constant (.universe level))) F)
        (motiveReplay : OperandReplay context (.pi .nat (.constant (.universe level))) F)
        (base : RuntimeOrigin context Z b) (baseReplay : OperandReplay context Z b)
        (step : RuntimeOrigin context (indNatStepType F) s) (stepReplay : OperandReplay context (indNatStepType F) s) :
        RuntimeSpine context (.indNat target ⟨.pi .nat (.constant (.universe level)), F⟩
          ⟨Z, b⟩ ⟨indNatStepType F, s⟩ level)
    | replace (head : RuntimeSpine context target)
        (motive : RuntimeOrigin context (.pi A (.constant (.universe level))) F)
        (motiveReplay : OperandReplay context (.pi A (.constant (.universe level))) F)
        (base : RuntimeOrigin context Z b) (baseReplay : OperandReplay context Z b) :
        RuntimeSpine context (.replace target ⟨.pi A (.constant (.universe level)), F⟩ ⟨Z, b⟩ level)
end

private def RuntimeOrigin.View {context : SemanticContext n} (expected : Value n) : Value n → Prop
  | .neutral stored head =>
    QuotedSpine context expected stored head ∧
      StableOperand context stored (.neutral stored head) ∧
      OperandReplay context stored (.neutral stored head) ∧ RuntimeSpine context head
  | .lam closure =>
    ∃ domain codomain, LambdaOrigin context (RuntimeOrigin context) (.pi domain codomain) closure ∧
      StableType context (.pi domain codomain) ∧
      DiagonalTypeComparison context context (.pi domain codomain) expected
  | .pair first second =>
    ∃ domain codomain result, StableType context (.sigma domain codomain) ∧
      DiagonalTypeComparison context context (.sigma domain codomain) expected ∧
      AppliesClosure codomain first result ∧ RuntimeOrigin context domain first ∧ RuntimeOrigin context result second
  | .add1 predecessor => RuntimeOrigin context .nat predecessor
  | .pi domain codomain | .sigma domain codomain =>
    ∃ i j, StableOperand context (.universe i) domain ∧ RuntimeOrigin context (.universe i) domain ∧
      CodeFamilyOrigin context (RuntimeOrigin context) domain codomain j
  | .eq carrier first second =>
    ∃ i, StableOperand context (.universe i) carrier ∧ RuntimeOrigin context (.universe i) carrier ∧
      RuntimeOrigin context carrier first ∧ RuntimeOrigin context carrier second
  | _ => True

private theorem RuntimeOrigin.View.convert {context : SemanticContext n} {A B value : Value n}
    (view : RuntimeOrigin.View (context := context) A value) (actual : StableType context A)
    (comparison : DiagonalTypeComparison context context A B) :
    RuntimeOrigin.View (context := context) B value := by
  cases value with
  | neutral stored head =>
    obtain ⟨⟨spine, stable, storedType⟩, operand, replay, origins⟩ := view
    exact ⟨⟨spine, stable, storedType.trans comparison actual⟩, operand, replay, origins⟩
  | lam closure =>
    obtain ⟨_, _, origin, stable, storedType⟩ := view
    exact ⟨_, _, origin, stable, storedType.trans comparison actual⟩
  | pair first second =>
    obtain ⟨_, _, _, stable, storedType, atFirst, fst, snd⟩ := view
    exact ⟨_, _, _, stable, storedType.trans comparison actual, atFirst, fst, snd⟩
  | add1 predecessor => exact view
  | pi _ _ | sigma _ _ | eq _ _ _ => exact view
  | _ => trivial

private theorem RuntimeOrigin.view {context : SemanticContext n} {A v : Value n}
    (origin : RuntimeOrigin context A v) : RuntimeOrigin.View (context := context) A v :=
  match origin with
  | .neutral spine stable replay operands =>
    ⟨⟨spine, stable.type, DiagonalTypeComparison.identical stable.type⟩, stable, replay, operands⟩
  | .lambda checked => by
    cases checked with
    | checked capture fixed origins expected replay opened body comparisons =>
      have stable : StableType context _ := capture.interpretType expected replay
      exact ⟨_, _, .checked capture fixed origins expected replay opened body comparisons, stable,
        DiagonalTypeComparison.identical stable⟩
  | .converted prior actual _ comparison => prior.view.convert actual comparison
  | .terminal tag => by cases tag <;> trivial
  | .pair stable atFirst first second =>
    ⟨_, _, _, stable, DiagonalTypeComparison.identical stable, atFirst, first, second⟩
  | .successor predecessor => predecessor
  | .piCode stable origin family | .sigmaCode stable origin family => ⟨_, _, stable, origin, family⟩
  | .equalityCode stable origin first second => ⟨_, stable, origin, first, second⟩
  | .same .. => True.intro
termination_by structural origin

theorem RuntimeOrigin.neutralView {context : SemanticContext n} {A stored : Value n}
    {head : Neutral n} (origin : RuntimeOrigin context A (.neutral stored head)) :
    QuotedSpine context A stored head ∧
      StableOperand context stored (.neutral stored head) ∧
      OperandReplay context stored (.neutral stored head) ∧ RuntimeSpine context head :=
  origin.view

theorem RuntimeOrigin.lambdaView {context : SemanticContext n} {A : Value n} {closure : Closure n}
    (origin : RuntimeOrigin context A (.lam closure)) :
    ∃ domain codomain, LambdaOrigin context (RuntimeOrigin context) (.pi domain codomain) closure ∧
      StableType context (.pi domain codomain) ∧ DiagonalTypeComparison context context (.pi domain codomain) A :=
  origin.view

theorem RuntimeOrigin.pairView {context : SemanticContext n} {A first second : Value n}
    (origin : RuntimeOrigin context A (.pair first second)) :
    ∃ domain codomain result, StableType context (.sigma domain codomain) ∧
      DiagonalTypeComparison context context (.sigma domain codomain) A ∧
      AppliesClosure codomain first result ∧ RuntimeOrigin context domain first ∧ RuntimeOrigin context result second :=
  origin.view

theorem RuntimeOrigin.predecessor {context : SemanticContext n} {A k : Value n}
    (origin : RuntimeOrigin context A (.add1 k)) : RuntimeOrigin context .nat k :=
  origin.view

theorem RuntimeOrigin.piView {context : SemanticContext n}
    (origin : RuntimeOrigin context T (.pi A C)) :
    ∃ i j, StableOperand context (.universe i) A ∧ RuntimeOrigin context (.universe i) A ∧
      CodeFamilyOrigin context (RuntimeOrigin context) A C j :=
  origin.view

theorem RuntimeOrigin.sigmaView {context : SemanticContext n}
    (origin : RuntimeOrigin context T (.sigma A C)) :
    ∃ i j, StableOperand context (.universe i) A ∧ RuntimeOrigin context (.universe i) A ∧
      CodeFamilyOrigin context (RuntimeOrigin context) A C j :=
  origin.view

theorem RuntimeOrigin.equalityView {context : SemanticContext n}
    (origin : RuntimeOrigin context T (.eq A a b)) :
    ∃ i, StableOperand context (.universe i) A ∧ RuntimeOrigin context (.universe i) A ∧
      RuntimeOrigin context A a ∧ RuntimeOrigin context A b :=
  origin.view

theorem RuntimeOrigin.ofReflected {context : SemanticContext n}
    (wf : context.WellFormed) (slot : Fin n)
    (found : context.values.lookup slot = .neutral stored (.var slot)) :
    RuntimeOrigin context stored (.neutral stored (.var slot)) := by
  have stable : StableOperand context (context.types.lookup slot) (context.values.lookup slot) :=
    fun sub => ⟨_, _, sub.leftReevaluation.lookup slot, sub.rightReevaluation.lookup slot, sub.lookup slot⟩
  have type := wf.replays.2.lookup slot
  rw [wf.reflectedType slot found] at type
  rw [wf.reflectedType slot found, found] at stable
  have value : Value.Reevaluates context.values (.neutral stored (.var slot)) (.neutral stored (.var slot)) := by
    rw [← found]
    exact wf.replays.1.lookup slot
  exact .neutral (SpineOrigin.of_reflected wf found) stable ⟨type, value⟩ .var

end Tartlet.Proofs
