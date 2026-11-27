import Tartlet.Semantics.Binding

namespace Tartlet.Semantics

/-- An ordered telescope of elaborated declarations. Each type and definition
    body uses the scope of the preceding declarations. Elaborated terms carry
    the levels used when interpreting the telescope. -/
-- ANCHOR: Context
inductive Context : Nat → Type where
  | empty : Context 0
  | bind (prior : Context n) (type : Term n) : Context (n + 1)
  | define (prior : Context n) (type body : Term n) : Context (n + 1)
-- ANCHOR_END: Context

/-- Read a declaration's type in the current scope, weakening it as needed. -/
def Context.lookupType (context : Context n) : Fin n → Term n :=
  match context with
  | .empty => Fin.elim0
  | .bind prior type | .define prior type _ =>
    Fin.cases type.weaken (fun index => (prior.lookupType index).weaken)

end Tartlet.Semantics
