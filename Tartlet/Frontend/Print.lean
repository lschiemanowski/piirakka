import Tartlet.Semantics.Program

namespace Tartlet.Frontend

open Tartlet.Semantics

private def form (head : String) (arguments : List String) : String :=
  "(" ++ String.intercalate " " (head :: arguments) ++ ")"

-- Extending the stem preserves its distinction from all earlier names.
private def binderPrefix (names : Fin n → String) : String :=
  (List.finRange n).foldl (fun stem slot =>
    let name := names slot
    if name.startsWith stem then name ++ "_" else stem) "x"

private def render (stem : String) (names : Fin n → String) : Syntax Level n → String
  | .var slot => names slot
  | .universe level => s!"U{level}"
  | .the type body => form "the" [render stem names type, render stem names body]
  | .lam body =>
    let name := s!"{stem}{n}"
    form "lambda" ["(" ++ name ++ ")", render stem (Fin.cases name names) body]
  | .pi domain codomain =>
    let name := s!"{stem}{n}"
    let binder := "(" ++ form name [render stem names domain] ++ ")"
    form "Pi" [binder, render stem (Fin.cases name names) codomain]
  | .sigma domain codomain =>
    let name := s!"{stem}{n}"
    let binder := "(" ++ form name [render stem names domain] ++ ")"
    form "Sigma" [binder, render stem (Fin.cases name names) codomain]
  | .app function argument => form (render stem names function) [render stem names argument]
  | .cons first second => form "cons" [render stem names first, render stem names second]
  | .car pair => form "car" [render stem names pair]
  | .cdr pair => form "cdr" [render stem names pair]
  | .nat => "Nat"
  | .zero => "zero"
  | .add1 predecessor => form "add1" [render stem names predecessor]
  | .indNat target motive base step _ =>
    form "ind-Nat" [render stem names target, render stem names motive, render stem names base,
      render stem names step]
  | .eq type left right => form "=" [render stem names type, render stem names left, render stem names right]
  | .same => "same"
  | .replace proof motive base _ =>
    form "replace" [render stem names proof, render stem names motive, render stem names base]
  | .trivial => "Trivial"
  | .sole => "sole"
  | .absurd => "Absurd"
  | .indAbsurd target type _ => form "ind-Absurd" [render stem names target, render stem names type]
  | .atom => "Atom"
  | .quote symbol => form "quote" [symbol]

/-- Print surface syntax with fresh binders and explicit universe levels.
The checker infers eliminator annotations again on resubmission. -/
def printTerm (names : Fin n → String) (term : Syntax Level n) : String :=
  render (binderPrefix names) names term

end Tartlet.Frontend
