import Tartlet.Semantics.Program

namespace Tartlet.Frontend

open Tartlet.Semantics

private inductive Printed where
  | numeral (value : Nat)
  | source (text : String)

private def Printed.text : Printed → String
  | .numeral value => toString value
  | .source text => text

private def form (head : String) (arguments : List Printed) : Printed :=
  .source ("(" ++ String.intercalate " " (head :: arguments.map Printed.text) ++ ")")

-- Extending the stem preserves its distinction from all earlier names.
private def binderPrefix (names : Fin n → String) : String :=
  (List.finRange n).foldl (fun stem slot =>
    let name := names slot
    if name.startsWith stem then name ++ "_" else stem) "x"

private def render (stem : String) (names : Fin n → String) : Syntax Level n → Printed
  | .var slot => .source (names slot)
  | .universe level => .source s!"U{level}"
  | .the .nat body =>
    -- A decimal token already supplies a Nat annotation on input.
    match render stem names body with
    | .numeral value => .numeral value
    | body => form "the" [.source "Nat", body]
  | .the type body => form "the" [render stem names type, render stem names body]
  | .lam body =>
    let name := s!"{stem}{n}"
    form "lambda" [.source ("(" ++ name ++ ")"), render stem (Fin.cases name names) body]
  | .pi domain codomain =>
    let name := s!"{stem}{n}"
    let binder := "(" ++ (form name [render stem names domain]).text ++ ")"
    form "Pi" [.source binder, render stem (Fin.cases name names) codomain]
  | .sigma domain codomain =>
    let name := s!"{stem}{n}"
    let binder := "(" ++ (form name [render stem names domain]).text ++ ")"
    form "Sigma" [.source binder, render stem (Fin.cases name names) codomain]
  | .app function argument => form (render stem names function).text [render stem names argument]
  | .cons first second => form "cons" [render stem names first, render stem names second]
  | .car pair => form "car" [render stem names pair]
  | .cdr pair => form "cdr" [render stem names pair]
  | .nat => .source "Nat"
  | .zero => .numeral 0
  | .add1 predecessor =>
    match render stem names predecessor with
    | .numeral value => .numeral (value + 1)
    | predecessor => form "add1" [predecessor]
  | .indNat target motive base step _ =>
    form "ind-Nat" [render stem names target, render stem names motive, render stem names base,
      render stem names step]
  | .eq type left right => form "=" [render stem names type, render stem names left, render stem names right]
  | .same => .source "same"
  | .replace proof motive base _ =>
    form "replace" [render stem names proof, render stem names motive, render stem names base]
  | .trivial => .source "Trivial"
  | .sole => .source "sole"
  | .absurd => .source "Absurd"
  | .indAbsurd target type _ => form "ind-Absurd" [render stem names target, render stem names type]
  | .atom => .source "Atom"
  | .quote symbol => form "quote" [.source symbol]

/-- Print surface syntax with fresh binders, explicit universe levels,
and decimal notation for concrete naturals.
The checker infers eliminator annotations again on resubmission. -/
def printTerm (names : Fin n → String) (term : Syntax Level n) : String :=
  (render (binderPrefix names) names term).text

end Tartlet.Frontend
