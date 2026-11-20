import Tartlet.Semantics.Syntax

namespace Tartlet.Semantics

/-- Recover the expression by dropping the inferred eliminator levels. -/
def Syntax.eraseLevels (term : Term n) : Expr n :=
  match term with
  | .var index => .var index
  | .universe level => .universe level
  | .the type body => .the type.eraseLevels body.eraseLevels
  | .pi domain codomain => .pi domain.eraseLevels codomain.eraseLevels
  | .lam body => .lam body.eraseLevels
  | .app function argument => .app function.eraseLevels argument.eraseLevels
  | .sigma domain codomain => .sigma domain.eraseLevels codomain.eraseLevels
  | .cons first second => .cons first.eraseLevels second.eraseLevels
  | .car pair => .car pair.eraseLevels
  | .cdr pair => .cdr pair.eraseLevels
  | .nat => .nat
  | .zero => .zero
  | .add1 predecessor => .add1 predecessor.eraseLevels
  | .indNat target motive base step _ =>
    .indNat target.eraseLevels motive.eraseLevels base.eraseLevels step.eraseLevels
  | .eq type left right => .eq type.eraseLevels left.eraseLevels right.eraseLevels
  | .same => .same
  | .replace proof motive base _ => .replace proof.eraseLevels motive.eraseLevels base.eraseLevels
  | .trivial => .trivial
  | .sole => .sole
  | .absurd => .absurd
  | .indAbsurd target resultType _ => .indAbsurd target.eraseLevels resultType.eraseLevels
  | .atom => .atom
  | .quote symbol => .quote symbol

end Tartlet.Semantics
