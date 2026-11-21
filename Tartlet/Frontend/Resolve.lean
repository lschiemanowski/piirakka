import Tartlet.Frontend.Reader
import Tartlet.Semantics.Program

namespace Tartlet.Frontend

open Tartlet.Semantics

private def universeLevel? (name : String) : Option Nat :=
  if name == "U" then some 0
  else if name.startsWith "U" then (name.drop 1).toNat?
  else none

private def reserved (name : String) : Bool :=
  (universeLevel? name).isSome ||
    ["define", "the", "Π", "Σ", "λ", "cons", "car", "cdr", "Nat", "zero", "add1",
      "ind-Nat", "=", "same", "replace", "Trivial", "sole", "Absurd", "ind-Absurd", "Atom", "quote"].contains name

private def failAt (form : SExpr) (message : String) : Except SourceError α :=
  .error ⟨form.position, message⟩

private def identifier (form : SExpr) : Except SourceError String := do
  match form with
  | .atom name _ =>
    if reserved name then failAt form s!"'{name}' is reserved"
    else if name.toNat?.isSome then failAt form "a numeral cannot be used as a name"
    else return name
  | _ => failAt form "expected a name"

private def successors : Nat → Expr n → Expr n
  | 0, term => term
  | n + 1, term => successors n (.add1 term)

private def resolveAtom (names : Fin n → String) (name : String) (position : Position) :
    Except SourceError (Expr n) := do
  if let some level := universeLevel? name then return .universe level
  if let some value := name.toNat? then return .the .nat (successors value .zero)
  match name with
  | "Nat" => return .nat
  | "zero" => return .zero
  | "Atom" => return .atom
  | "Trivial" => return .trivial
  | "sole" => return .sole
  | "Absurd" => return .absurd
  | "same" => return .same
  | _ =>
    let name ← identifier (.atom name position)
    match (List.finRange n).find? (fun slot => names slot == name) with
    | some slot => return .var slot
    | none => throw ⟨position, s!"unknown name '{name}'"⟩

/-- Resolve directly into scope-indexed expressions. A binder's domain
uses the old scope and its body resolves in the extended scope. -/
def resolveExpr (names : Fin n → String) (form : SExpr) : Except SourceError (Expr n) := do
  match form with
  | .atom name position => resolveAtom names name position
  | .list [.atom "λ" _, .list [parameter] _, body] _ =>
    let name ← identifier parameter
    return .lam (← resolveExpr (Fin.cases name names) body)
  | .list [.atom "Π" _, .list [.list [parameter, domain] _] _, codomain] _ =>
    let name ← identifier parameter
    return .pi (← resolveExpr names domain) (← resolveExpr (Fin.cases name names) codomain)
  | .list [.atom "Σ" _, .list [.list [parameter, domain] _] _, codomain] _ =>
    let name ← identifier parameter
    return .sigma (← resolveExpr names domain) (← resolveExpr (Fin.cases name names) codomain)
  | .list [.atom "the" _, type, body] _ =>
    return .the (← resolveExpr names type) (← resolveExpr names body)
  | .list [.atom "cons" _, first, second] _ =>
    return .cons (← resolveExpr names first) (← resolveExpr names second)
  | .list [.atom "car" _, pair] _ => return .car (← resolveExpr names pair)
  | .list [.atom "cdr" _, pair] _ => return .cdr (← resolveExpr names pair)
  | .list [.atom "add1" _, predecessor] _ => return .add1 (← resolveExpr names predecessor)
  | .list [.atom "ind-Nat" _, target, motive, base, step] _ =>
    return .indNat (← resolveExpr names target) (← resolveExpr names motive)
      (← resolveExpr names base) (← resolveExpr names step)
  | .list [.atom "=" _, type, left, right] _ =>
    return .eq (← resolveExpr names type) (← resolveExpr names left) (← resolveExpr names right)
  | .list [.atom "replace" _, proof, motive, base] _ =>
    return .replace (← resolveExpr names proof) (← resolveExpr names motive) (← resolveExpr names base)
  | .list [.atom "ind-Absurd" _, target, type] _ =>
    return .indAbsurd (← resolveExpr names target) (← resolveExpr names type)
  | .list [.atom "quote" _, .atom symbol _] _ => return .quote symbol
  | .list (.atom "define" _ :: _) _ => failAt form "define is only allowed at the top level"
  | .list items _ =>
    if let .atom keyword _ :: _ := items then
      if reserved keyword then failAt form s!"malformed '{keyword}' expression"
    match items with
    | function :: first :: rest =>
      let head ← resolveExpr names function
      let argument ← resolveExpr names first
      rest.attach.foldlM (fun application arg => do
        return .app application (← resolveExpr names arg.val)) (.app head argument)
    | _ => failAt form "an application needs a function and an argument"
termination_by sizeOf form
decreasing_by
  all_goals first
    | decreasing_trivial
    | have smaller := List.sizeOf_lt_of_mem arg.property
      simp_wf
      omega

/-- Definitions enter the name scope only after their bodies are
resolved. The runner checks freshness against the actual session. -/
def resolveProgram (names : Fin n → String) (forms : List SExpr) :
    Except SourceError (Σ m, Program n m) :=
  match forms with
  | [] => .ok ⟨n, .nil⟩
  | .list [.atom "define" _, parameter, body] _ :: rest => do
    let name ← identifier parameter
    let body ← resolveExpr names body
    let ⟨scope, remaining⟩ ← resolveProgram (Fin.cases name names) rest
    return ⟨scope, .cons (.define name body) remaining⟩
  | .list (.atom "define" _ :: _) position :: _ => throw ⟨position, "expected (define name expression)"⟩
  | form :: rest => do
    let expression ← resolveExpr names form
    let ⟨scope, remaining⟩ ← resolveProgram names rest
    return ⟨scope, .cons (.expression expression) remaining⟩

end Tartlet.Frontend
