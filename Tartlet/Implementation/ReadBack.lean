import Tartlet.Implementation.Evaluation
import Tartlet.Semantics.Weakening

namespace Tartlet.Implementation

open Tartlet.Semantics

mutual
  def readType (type : Value n) : Computation (Term n) := do
    match type with
    | .nat => pure .nat
    | .atom => pure .atom
    | .trivial => pure .trivial
    | .absurd => pure .absurd
    | .universe level => pure (.universe level)
    | .pi domain codomain =>
      return .pi (← readType domain)
        (← readType (← applyClosure codomain.weaken domain.freshNeutral))
    | .sigma domain codomain =>
      return .sigma (← readType domain)
        (← readType (← applyClosure codomain.weaken domain.freshNeutral))
    | .eq carrier left right =>
      return .eq (← readType carrier) (← readTerm carrier left) (← readTerm carrier right)
    | .neutral (.universe _) computation => readNeutral computation
    | _ => throw .unexpectedShape
  partial_fixpoint

  def readTerm (type value : Value n) : Computation (Term n) := do
    match type, value with
    | .nat, .zero => pure .zero
    | .nat, .add1 predecessor => return .add1 (← readTerm .nat predecessor)
    | .trivial, _ => pure .sole
    | .atom, .quote symbol => pure (.quote symbol)
    | .eq .., .same => pure .same
    | .universe _, type => readType type
    -- ANCHOR: readTerm.pi
    | .pi domain codomain, function =>
      let fresh := domain.freshNeutral
      let resultType ← applyClosure codomain.weaken fresh
      let result ← applyValue function.weaken fresh
      return .lam (← readTerm resultType result)
    -- ANCHOR_END: readTerm.pi
    | .sigma domain codomain, pair =>
      let first ← projectFirst pair
      let secondType ← applyClosure codomain first
      let second ← projectSecond pair
      return .cons (← readTerm domain first) (← readTerm secondType second)
    | .absurd, .neutral .absurd computation => return .the .absurd (← readNeutral computation)
    | .nat, .neutral _ computation | .atom, .neutral _ computation
    | .eq .., .neutral _ computation | .neutral .., .neutral _ computation => readNeutral computation
    | _, _ => throw .unexpectedShape
  partial_fixpoint

  def readNeutral (computation : Neutral n) : Computation (Term n) := do
    match computation with
    | .var index => pure (.var index)
    | .app function argument =>
      return .app (← readNeutral function) (← readTerm argument.type argument.value)
    | .car pair => return .car (← readNeutral pair)
    | .cdr pair => return .cdr (← readNeutral pair)
    | .indNat target motive base step level =>
      return .indNat (← readNeutral target) (← readTerm motive.type motive.value)
        (← readTerm base.type base.value) (← readTerm step.type step.value) level
    | .replace proof motive base level =>
      return .replace (← readNeutral proof) (← readTerm motive.type motive.value)
        (← readTerm base.type base.value) level
    | .indAbsurd target resultType level =>
      return .indAbsurd (.the .absurd (← readNeutral target))
        (← readTerm resultType.type resultType.value) level
  partial_fixpoint
end

end Tartlet.Implementation
