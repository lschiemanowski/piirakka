import Tartlet.Semantics.Evaluation

namespace Tartlet.Implementation

open Tartlet.Semantics

-- ANCHOR: Rejection
inductive Rejection where
  | cannotSynthesize
  | unexpectedShape
  | conversion
  deriving Repr, DecidableEq
-- ANCHOR_END: Rejection

/-- The outer option is the partial computation. A returned error is a rejection. -/
-- ANCHOR: Computation
abbrev Computation (α : Type) := ExceptT Rejection Option α
-- ANCHOR_END: Computation

-- ANCHOR: Returns
def Computation.Returns (computation : Computation α) (value : α) : Prop :=
  computation.run = some (.ok value)
-- ANCHOR_END: Returns

-- ANCHOR: Finishes
def Computation.Finishes (computation : Computation α) : Prop :=
  ∃ result, computation.run = some result
-- ANCHOR_END: Finishes

-- ANCHOR: projectFirst
def projectFirst (pair : Value n) : Computation (Value n) :=
  match pair with
  | .pair first _ => pure first
  | .neutral (.sigma domain _) pair => pure (.neutral domain (.car pair))
  | _ => throw .unexpectedShape
-- ANCHOR_END: projectFirst

mutual
  -- ANCHOR: eval
  def eval (env : Environment n m) (term : Term m) :
      Computation (Value n) := do
    match term with
    | .var index => pure (env.lookup index)
    | .universe level => pure (.universe level)
    | .the _ body => eval env body
    | .pi domain codomain =>
      return .pi (← eval env domain) (.syntax env codomain)
    | .lam body => pure (.lam (.syntax env body))
    | .app function argument =>
      applyValue (← eval env function) (← eval env argument)
  -- ANCHOR_END: eval
    | .sigma domain codomain =>
      return .sigma (← eval env domain) (.syntax env codomain)
    | .cons first second => return .pair (← eval env first) (← eval env second)
    | .car pair => projectFirst (← eval env pair)
    | .cdr pair => projectSecond (← eval env pair)
    | .nat => pure .nat
    | .zero => pure .zero
    | .add1 predecessor => return .add1 (← eval env predecessor)
    | .indNat target motive base step level =>
      inductNat (← eval env target) (← eval env motive) (← eval env base) (← eval env step) level
    | .eq type left right => return .eq (← eval env type) (← eval env left) (← eval env right)
    | .same => pure .same
    | .replace proof motive base level =>
      transport (← eval env proof) (← eval env motive) (← eval env base) level
    | .trivial => pure .trivial
    | .sole => pure .sole
    | .absurd => pure .absurd
    | .indAbsurd target resultType level =>
      match ← eval env target with
      | .neutral .absurd target =>
        let resultType ← eval env resultType
        return .neutral resultType (.indAbsurd target ⟨.universe level, resultType⟩ level)
      | _ => throw .unexpectedShape
    | .atom => pure .atom
    | .quote symbol => pure (.quote symbol)
  partial_fixpoint

  -- ANCHOR: applyValue
  def applyValue (function argument : Value n) : Computation (Value n) := do
    match function with
    | .lam (.syntax env body) => eval (env.extend argument) body
    | .neutral (.pi domain codomain) function =>
      let resultType ← applyValue (.lam codomain) argument
      return .neutral resultType (.app function ⟨domain, argument⟩)
    | _ => throw .unexpectedShape
  partial_fixpoint
  -- ANCHOR_END: applyValue

  def projectSecond (pair : Value n) : Computation (Value n) := do
    match pair with
    | .pair _ second => pure second
    | .neutral (.sigma domain codomain) pair =>
      let resultType ← applyValue (.lam codomain) (.neutral domain (.car pair))
      return .neutral resultType (.cdr pair)
    | _ => throw .unexpectedShape
  partial_fixpoint

  def transport (proof motive base : Value n) (level : Nat) : Computation (Value n) := do
    match proof with
    | .same => pure base
    | .neutral (.eq carrier left right) proof =>
      let baseType ← applyValue motive left
      let resultType ← applyValue motive right
      let motiveType := Value.pi carrier (.constant (.universe level))
      return .neutral resultType (.replace proof ⟨motiveType, motive⟩ ⟨baseType, base⟩ level)
    | _ => throw .unexpectedShape
  partial_fixpoint

  def inductNat (target motive base step : Value n) (level : Nat) : Computation (Value n) := do
    match target with
    | .zero => pure base
    | .add1 predecessor =>
      let stepAtPredecessor ← applyValue step predecessor
      let hypothesis ← inductNat predecessor motive base step level
      applyValue stepAtPredecessor hypothesis
    | .neutral .nat target =>
      let baseType ← applyValue motive .zero
      let resultType ← applyValue motive (.neutral .nat target)
      let motiveType := Value.pi .nat (.constant (.universe level))
      return .neutral resultType (.indNat target ⟨motiveType, motive⟩
        ⟨baseType, base⟩ ⟨indNatStepType motive, step⟩ level)
    | _ => throw .unexpectedShape
  partial_fixpoint
end

def applyClosure (closure : Closure n) (argument : Value n) : Computation (Value n) :=
  applyValue (.lam closure) argument

end Tartlet.Implementation
