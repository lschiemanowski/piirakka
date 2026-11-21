import Tartlet.Frontend.Resolve
import Tartlet.Frontend.Print
import Tartlet.Implementation.Program

namespace Tartlet.Frontend

open Tartlet.Semantics Tartlet.Implementation

abbrev Session := Σ n, Program.State n

def Session.empty : Session := ⟨0, .empty⟩

private def describeFailure : ProgramFailure → String
  | .duplicateDefinition name => s!"'{name}' is already defined"
  | .rejected .cannotSynthesize => "this expression needs a type annotation"
  | .rejected .unexpectedShape => "unexpected type or value"
  | .rejected .conversion => "types or values do not agree"
  | .unfinished => "the core computation did not return a result"

/-- Run one batch of forms in an existing session.
An error exposes neither the provisional state nor buffered output. -/
def Session.submitForms (session : Session) (forms : List SExpr) : Except SourceError (Session × List String) := do
  let ⟨scope, program⟩ ← resolveProgram session.2.names forms
  match runProgram session.2 program with
  | .ok (state, outputs) =>
    return (⟨scope, state⟩, outputs.map (fun output => printTerm output.names output.term))
  | .error error =>
    let position := (forms[error.formNumber - 1]?).map SExpr.position |>.getD {}
    throw ⟨position, describeFailure error.failure⟩

def Session.submit (session : Session) (source : String) : Except SourceError (Session × List String) := do
  session.submitForms (← readSExprs source)

end Tartlet.Frontend
