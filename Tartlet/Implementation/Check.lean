import Tartlet.Implementation.Conversion
import Tartlet.Semantics.ContextInterpretation

namespace Tartlet.Implementation

open Tartlet.Semantics

-- ANCHOR: SynthResult
structure SynthResult (n : Nat) where
  term : Term n
  type : Value n
-- ANCHOR_END: SynthResult

structure FormationResult (n : Nat) where
  term : Term n
  value : Value n
  level : Nat

mutual
  def synth (context : SemanticContext n) (expression : Expr n) : Computation (SynthResult n) := do
    match expression with
    | .var index => return ⟨.var index, context.types.lookup index⟩
    | .universe level => return ⟨.universe level, .universe (level + 1)⟩
    | .nat => return ⟨.nat, .universe 0⟩
    | .atom => return ⟨.atom, .universe 0⟩
    | .trivial => return ⟨.trivial, .universe 0⟩
    | .absurd => return ⟨.absurd, .universe 0⟩
    | .the type body =>
      let formed ← formType context type
      return ⟨.the formed.term (← check context body formed.value), formed.value⟩
    | .pi domain codomain =>
      let domain ← formType context domain
      let codomain ← formType (context.bind domain.value) codomain
      return ⟨.pi domain.term codomain.term, .universe (max domain.level codomain.level)⟩
    | .sigma domain codomain =>
      let domain ← formType context domain
      let codomain ← formType (context.bind domain.value) codomain
      return ⟨.sigma domain.term codomain.term, .universe (max domain.level codomain.level)⟩
    -- ANCHOR: synth.app
    | .app function argument =>
      let function ← synth context function
      match function.type with
      | .pi domain codomain =>
        let argument ← check context argument domain
        let value ← eval context.values argument
        return ⟨.app function.term argument, ← applyClosure codomain value⟩
      | _ => throw .unexpectedShape
    -- ANCHOR_END: synth.app
    | .car pair =>
      let pair ← synth context pair
      match pair.type with
      | .sigma domain _ => return ⟨.car pair.term, domain⟩
      | _ => throw .unexpectedShape
    | .cdr pair =>
      let pair ← synth context pair
      match pair.type with
      | .sigma _ codomain =>
        let first ← projectFirst (← eval context.values pair.term)
        return ⟨.cdr pair.term, ← applyClosure codomain first⟩
      | _ => throw .unexpectedShape
    | .eq carrier left right =>
      let carrier ← formType context carrier
      let left ← check context left carrier.value
      let right ← check context right carrier.value
      return ⟨.eq carrier.term left right, .universe carrier.level⟩
    | .indNat target motive base step _ =>
      let target ← check context target .nat
      let motive ← formFamily context motive .nat
      let base ← check context base (← applyValue motive.value .zero)
      let step ← check context step (indNatStepType motive.value)
      let resultType ← applyValue motive.value (← eval context.values target)
      return ⟨.indNat target motive.term base step motive.level, resultType⟩
    | .replace proof motive base _ =>
      let proof ← synth context proof
      match proof.type with
      | .eq carrier left right =>
        let motive ← formFamily context motive carrier
        let base ← check context base (← applyValue motive.value left)
        return ⟨.replace proof.term motive.term base motive.level, ← applyValue motive.value right⟩
      | _ => throw .unexpectedShape
    | .indAbsurd target resultType _ =>
      let target ← check context target .absurd
      let resultType ← formType context resultType
      return ⟨.indAbsurd target resultType.term resultType.level, resultType.value⟩
    | .lam _ | .cons _ _ | .zero | .add1 _ | .sole | .quote _ | .same =>
      throw .cannotSynthesize
  partial_fixpoint

  -- ANCHOR: check.lam
  def check (context : SemanticContext n) (expression : Expr n)
      (expected : Value n) : Computation (Term n) := do
    match expression with
    | .lam body =>
      match expected with
      | .pi domain codomain =>
        let type ← applyClosure codomain.weaken domain.freshNeutral
        return .lam (← check (context.bind domain) body type)
      | _ => throw .unexpectedShape
  -- ANCHOR_END: check.lam
    | .cons first second =>
      match expected with
      | .sigma domain codomain =>
        let first ← check context first domain
        let secondType ← applyClosure codomain (← eval context.values first)
        return .cons first (← check context second secondType)
      | _ => throw .unexpectedShape
    | .zero =>
      match expected with
      | .nat => pure .zero
      | _ => throw .unexpectedShape
    | .add1 predecessor =>
      match expected with
      | .nat => return .add1 (← check context predecessor .nat)
      | _ => throw .unexpectedShape
    | .sole =>
      match expected with
      | .trivial => pure .sole
      | _ => throw .unexpectedShape
    | .quote symbol =>
      match expected with
      | .atom => pure (.quote symbol)
      | _ => throw .unexpectedShape
    | .same =>
      match expected with
      | .eq carrier left right =>
        compareValues carrier left right
        return .same
      | _ => throw .unexpectedShape
    -- ANCHOR: check.conv
    | expression =>
      let actual ← synth context expression
      compareTypes actual.type expected
      return actual.term
  partial_fixpoint
    -- ANCHOR_END: check.conv

  def formType (context : SemanticContext n) (expression : Expr n) : Computation (FormationResult n) := do
    let synthesized ← synth context expression
    match synthesized.type with
    | .universe level => return ⟨synthesized.term, ← eval context.values synthesized.term, level⟩
    | _ => throw .unexpectedShape
  partial_fixpoint

  def formFamily (context : SemanticContext n) (expression : Expr n) (domain : Value n) :
      Computation (FormationResult n) := do
    match expression with
    | .lam body =>
      let body ← formType (context.bind domain) body
      return ⟨.lam body.term, .lam (.syntax context.values body.term), body.level⟩
    | expression =>
      let synthesized ← synth context expression
      match synthesized.type with
      | .pi actualDomain codomain =>
        compareTypes actualDomain domain
        match ← applyClosure codomain.weaken domain.freshNeutral with
        | .universe level => return ⟨synthesized.term, ← eval context.values synthesized.term, level⟩
        | _ => throw .unexpectedShape
      | _ => throw .unexpectedShape
  partial_fixpoint
end

-- ANCHOR: normalize
def normalize (context : SemanticContext n) (expression : Expr n) :
    Computation (Term n) := do
  let synthesized ← synth context expression
  let value ← eval context.values synthesized.term
  return .the (← readType synthesized.type)
    (← readTerm synthesized.type value)
-- ANCHOR_END: normalize

end Tartlet.Implementation
