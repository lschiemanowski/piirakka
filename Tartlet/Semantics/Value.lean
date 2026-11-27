import Tartlet.Semantics.Term

namespace Tartlet.Semantics

mutual
  /-- A semantic value in a scope of `n` bindings. Types are also values. -/
  -- ANCHOR: Value
  inductive Value (n : Nat) where
    | universe (level : Nat)
    | pi (domain : Value n) (codomain : Closure n)
    | lam (body : Closure n)
    | sigma (domain : Value n) (codomain : Closure n)
    | pair (first second : Value n)
    | nat
    | zero
    | add1 (predecessor : Value n)
    | eq (type left right : Value n)
    | same
    | trivial
    | sole
    | absurd
    | atom
    | quote (symbol : String)
    | neutral (type : Value n) (computation : Neutral n)
  -- ANCHOR_END: Value

  /-- An elaborated body together with the environment of its lexical scope. The body
      has one additional slot for its argument. -/
  -- ANCHOR: Closure
  inductive Closure (n : Nat) where
    | syntax (environment : Environment n m) (body : Term (m + 1))
  -- ANCHOR_END: Closure

  /-- An environment with `m` slots, whose values all live in scope `n`. -/
  -- ANCHOR: Environment
  inductive Environment (n : Nat) : Nat → Type where
    | empty : Environment n 0
    | extend (prior : Environment n m) (value : Value n) :
        Environment n (m + 1)
  -- ANCHOR_END: Environment

  /-- An unknown variable or a computation blocked on one. -/
  -- ANCHOR: Neutral
  inductive Neutral (n : Nat) where
    | var (index : Fin n)
    | app (function : Neutral n) (argument : TypedValue n)
    | car (pair : Neutral n)
    | cdr (pair : Neutral n)
    | indNat (target : Neutral n) (motive base step : TypedValue n)
        (level : Nat)
    | replace (proof : Neutral n) (motive base : TypedValue n) (level : Nat)
    | indAbsurd (target : Neutral n) (resultType : TypedValue n)
        (level : Nat)
  -- ANCHOR_END: Neutral

  /-- An operand stored with the semantic type used for its read-back. -/
  -- ANCHOR: TypedValue
  structure TypedValue (n : Nat) where
    type : Value n
    value : Value n
  -- ANCHOR_END: TypedValue
end

/-- A closure that yields its captured value for every argument. Its body
    reads slot `1`, immediately after the argument in slot `0`. -/
-- ANCHOR: constant
def Closure.constant (value : Value n) : Closure n :=
  .syntax (.extend .empty value) (.var 1)
-- ANCHOR_END: constant

/-- Read a lexical slot. Index zero selects the most recently added value. -/
-- ANCHOR: lookup
def Environment.lookup (environment : Environment n m) : Fin m → Value n :=
  match environment with
  | .empty => Fin.elim0
  | .extend prior value => Fin.cases value prior.lookup
-- ANCHOR_END: lookup

end Tartlet.Semantics
