import Tartlet.Semantics.Binding
import Tartlet.Semantics.Value

namespace Tartlet.Semantics

mutual
  /-- Reindex a value's references to the ambient scope. Descend into semantic
      types and the operands of blocked computations as well as ordinary values. -/
  def Value.rename (ρ : Renaming n m) (value : Value n) : Value m :=
    match value with
    | .universe level => .universe level
    | .pi domain codomain => .pi (domain.rename ρ) (codomain.rename ρ)
    | .lam body => .lam (body.rename ρ)
    | .sigma domain codomain => .sigma (domain.rename ρ) (codomain.rename ρ)
    | .pair first second => .pair (first.rename ρ) (second.rename ρ)
    | .nat => .nat
    | .zero => .zero
    | .add1 predecessor => .add1 (predecessor.rename ρ)
    | .eq type left right => .eq (type.rename ρ) (left.rename ρ) (right.rename ρ)
    | .same => .same
    | .trivial => .trivial
    | .sole => .sole
    | .absurd => .absurd
    | .atom => .atom
    | .quote symbol => .quote symbol
    | .neutral type computation => .neutral (type.rename ρ) (computation.rename ρ)

  /-- A closure body uses lexical slots. Reindexing the ambient scope acts on
      the values captured in those slots and reuses the body verbatim. -/
  -- ANCHOR: Closure.rename
  def Closure.rename (ρ : Renaming n m) (closure : Closure n) : Closure m :=
    match closure with
    | .syntax environment body => .syntax (environment.rename ρ) body
  -- ANCHOR_END: Closure.rename

  /-- Reindex each stored value while preserving the lexical slot layout. -/
  -- ANCHOR: Environment.rename
  def Environment.rename (ρ : Renaming n m)
      (environment : Environment n slots) : Environment m slots :=
    match environment with
    | .empty => .empty
    | .extend prior value => .extend (prior.rename ρ) (value.rename ρ)
  -- ANCHOR_END: Environment.rename

  /-- Rename a neutral's head variable and the typed operands of its eliminations. -/
  def Neutral.rename (ρ : Renaming n m) (neutral : Neutral n) : Neutral m :=
    match neutral with
    | .var index => .var (ρ index)
    | .app function argument => .app (function.rename ρ) (argument.rename ρ)
    | .car pair => .car (pair.rename ρ)
    | .cdr pair => .cdr (pair.rename ρ)
    | .indNat target motive base step level =>
      .indNat (target.rename ρ) (motive.rename ρ) (base.rename ρ) (step.rename ρ) level
    | .replace proof motive base level =>
      .replace (proof.rename ρ) (motive.rename ρ) (base.rename ρ) level
    | .indAbsurd target resultType level =>
      .indAbsurd (target.rename ρ) (resultType.rename ρ) level

  /-- Reindex both parts of a typed operand in the same ambient scope. -/
  def TypedValue.rename (ρ : Renaming n m) (operand : TypedValue n) : TypedValue m :=
    match operand with
    | ⟨type, value⟩ => ⟨type.rename ρ, value.rename ρ⟩
end

/-- Make room at index `0` for the fresh neutral used by typed read-back in
    `eq-read-back`. Every existing ambient reference shifts up by one. -/
-- ANCHOR: Value.weaken
def Value.weaken (value : Value n) : Value (n + 1) := value.rename Fin.succ
-- ANCHOR_END: Value.weaken

/-- The fresh typed neutral `x̂` from `def-read-back`. In the extended scope,
    the neutral is at index `0` and its type refers to the earlier bindings
    through weakening. -/
-- ANCHOR: freshNeutral
def Value.freshNeutral (type : Value n) : Value (n + 1) :=
  .neutral type.weaken (.var 0)
-- ANCHOR_END: freshNeutral

/-- Move a closure into the ambient scope extended by one binding. -/
def Closure.weaken (closure : Closure n) : Closure (n + 1) := closure.rename Fin.succ

/-- Move the values in an environment into the ambient scope extended by one binding. -/
def Environment.weaken (environment : Environment n slots) : Environment (n + 1) slots :=
  environment.rename Fin.succ

end Tartlet.Semantics
