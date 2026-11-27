namespace Tartlet.Semantics

/-- Tartlet syntax in a scope of `n` bindings. Variable index `0` refers to
    the most recent binding. `Level` supplies the inferred eliminator levels
    in elaborated terms. The default `()` applies to source expressions. -/
-- ANCHOR: Syntax
inductive Syntax (Level : Type) : Nat → Type where
  | var (index : Fin n) : Syntax Level n
  | universe (level : Nat) : Syntax Level n
  | the (type body : Syntax Level n) : Syntax Level n
  | pi (domain : Syntax Level n) (codomain : Syntax Level (n + 1)) :
      Syntax Level n
  | lam (body : Syntax Level (n + 1)) : Syntax Level n
  | app (function argument : Syntax Level n) : Syntax Level n
  | sigma (domain : Syntax Level n) (codomain : Syntax Level (n + 1)) :
      Syntax Level n
  | cons (first second : Syntax Level n) : Syntax Level n
  | car (pair : Syntax Level n) : Syntax Level n
  | cdr (pair : Syntax Level n) : Syntax Level n
  | nat : Syntax Level n
  | zero : Syntax Level n
  | add1 (predecessor : Syntax Level n) : Syntax Level n
  | indNat (target motive base step : Syntax Level n)
      (level : Level := by exact ()) : Syntax Level n
  | eq (type left right : Syntax Level n) : Syntax Level n
  | same : Syntax Level n
  | replace (proof motive base : Syntax Level n)
      (level : Level := by exact ()) : Syntax Level n
  | trivial : Syntax Level n
  | sole : Syntax Level n
  | absurd : Syntax Level n
  | indAbsurd (target resultType : Syntax Level n)
      (level : Level := by exact ()) : Syntax Level n
  | atom : Syntax Level n
  | quote (symbol : String) : Syntax Level n
  deriving Repr, DecidableEq
-- ANCHOR_END: Syntax

/-- Source expressions have no inferred level information. A closed
    expression has type `Expr 0`. -/
-- ANCHOR: Expr
abbrev Expr := Syntax Unit
-- ANCHOR_END: Expr

/-- Elaborated terms record the level of each motive's codomain universe
    or, for empty elimination, the universe containing the result type. -/
-- ANCHOR: Term
abbrev Term := Syntax Nat
-- ANCHOR_END: Term

end Tartlet.Semantics
