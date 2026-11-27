import Tartlet.Semantics.Syntax

namespace Tartlet.Semantics

/-- A map from variable positions in one scope to positions in another. -/
-- ANCHOR: Renaming
abbrev Renaming (n m : Nat) := Fin n → Fin m
-- ANCHOR_END: Renaming

/-- Extend a renaming under a binder, where index zero refers to the new binding. -/
def Renaming.lift (ρ : Renaming n m) : Renaming (n + 1) (m + 1) :=
  Fin.cases 0 (fun index => (ρ index).succ)

/-- Rename the variables supplied by an expression's ambient scope. -/
def Syntax.rename (ρ : Renaming n m) (expression : Syntax Level n) : Syntax Level m :=
  match expression with
  | .var index => .var (ρ index)
  | .universe level => .universe level
  | .the type body => .the (type.rename ρ) (body.rename ρ)
  | .pi domain codomain => .pi (domain.rename ρ) (codomain.rename ρ.lift)
  | .lam body => .lam (body.rename ρ.lift)
  | .app function argument => .app (function.rename ρ) (argument.rename ρ)
  | .sigma domain codomain => .sigma (domain.rename ρ) (codomain.rename ρ.lift)
  | .cons first second => .cons (first.rename ρ) (second.rename ρ)
  | .car pair => .car (pair.rename ρ)
  | .cdr pair => .cdr (pair.rename ρ)
  | .nat => .nat
  | .zero => .zero
  | .add1 predecessor => .add1 (predecessor.rename ρ)
  | .indNat target motive base step level =>
    .indNat (target.rename ρ) (motive.rename ρ) (base.rename ρ) (step.rename ρ) level
  | .eq type left right => .eq (type.rename ρ) (left.rename ρ) (right.rename ρ)
  | .same => .same
  | .replace proof motive base level => .replace (proof.rename ρ) (motive.rename ρ) (base.rename ρ) level
  | .trivial => .trivial
  | .sole => .sole
  | .absurd => .absurd
  | .indAbsurd target resultType level => .indAbsurd (target.rename ρ) (resultType.rename ρ) level
  | .atom => .atom
  | .quote symbol => .quote symbol

/-- Extend the ambient scope by one binding, shifting existing references. -/
-- ANCHOR: weaken
def Syntax.weaken (expression : Syntax Level n) : Syntax Level (n + 1) :=
  expression.rename Fin.succ
-- ANCHOR_END: weaken

/-- A simultaneous substitution of expressions in scope `m` for variables in scope `n`. -/
abbrev Substitution (n m : Nat) (Level : Type := Unit) := Fin n → Syntax Level m

def Substitution.id : Substitution n n Level := Syntax.var

/-- Supply a replacement for the innermost variable of the extended scope. -/
def Substitution.cons (replacement : Syntax Level m) (σ : Substitution n m Level) :
    Substitution (n + 1) m Level :=
  Fin.cases replacement σ

/-- Under a binder, preserve its variable and weaken each outer replacement. -/
def Substitution.lift (σ : Substitution n m Level) : Substitution (n + 1) (m + 1) Level :=
  Substitution.cons (.var 0) (fun index => (σ index).weaken)

/-- Apply a simultaneous, capture-avoiding substitution. -/
def Syntax.subst (σ : Substitution n m Level) (expression : Syntax Level n) : Syntax Level m :=
  match expression with
  | .var index => σ index
  | .universe level => .universe level
  | .the type body => .the (type.subst σ) (body.subst σ)
  | .pi domain codomain => .pi (domain.subst σ) (codomain.subst σ.lift)
  | .lam body => .lam (body.subst σ.lift)
  | .app function argument => .app (function.subst σ) (argument.subst σ)
  | .sigma domain codomain => .sigma (domain.subst σ) (codomain.subst σ.lift)
  | .cons first second => .cons (first.subst σ) (second.subst σ)
  | .car pair => .car (pair.subst σ)
  | .cdr pair => .cdr (pair.subst σ)
  | .nat => .nat
  | .zero => .zero
  | .add1 predecessor => .add1 (predecessor.subst σ)
  | .indNat target motive base step level =>
    .indNat (target.subst σ) (motive.subst σ) (base.subst σ) (step.subst σ) level
  | .eq type left right => .eq (type.subst σ) (left.subst σ) (right.subst σ)
  | .same => .same
  | .replace proof motive base level => .replace (proof.subst σ) (motive.subst σ) (base.subst σ) level
  | .trivial => .trivial
  | .sole => .sole
  | .absurd => .absurd
  | .indAbsurd target resultType level => .indAbsurd (target.subst σ) (resultType.subst σ) level
  | .atom => .atom
  | .quote symbol => .quote symbol

/-- Replace the innermost variable with an expression from the outer scope. -/
def Syntax.instantiate (body : Syntax Level (n + 1)) (argument : Syntax Level n) : Syntax Level n :=
  body.subst (Substitution.cons argument Substitution.id)

end Tartlet.Semantics
