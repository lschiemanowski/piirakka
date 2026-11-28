import Tartlet.Implementation.Check
import Tartlet.Semantics.Program

namespace Tartlet.Implementation

open Tartlet.Semantics

-- ANCHOR: ProgramFailure
inductive ProgramFailure where
  | duplicateDefinition (name : String)
  | rejected (reason : Rejection)
  | unfinished
  deriving Repr, DecidableEq
-- ANCHOR_END: ProgramFailure

structure ProgramError where
  formNumber : Nat
  failure : ProgramFailure
  deriving Repr, DecidableEq

/-- Turn the outcome of a core computation into a result of the runner. A
    computation without a result is reported as unfinished. -/
-- ANCHOR: finish
def finish (computation : Computation α) : Except ProgramFailure α :=
  match computation.run with
  | some (.ok value) => .ok value
  | some (.error reason) => .error (.rejected reason)
  | none => .error .unfinished
-- ANCHOR_END: finish

-- ANCHOR: executeForm
def executeForm (state : Program.State n) (form : Form n m) :
    Except ProgramFailure (Program.State m × Option Program.Output) :=
  match form with
  | .expression expression => do
    let term ← finish (normalize state.context expression)
    return (state, some ⟨_, state.names, term⟩)
  | .define name body => do
    if (List.finRange _).any (fun slot => state.names slot == name) then
      throw (.duplicateDefinition name)
    let result ← finish (synth state.context body)
    let value ← finish (eval state.context.values result.term)
    return (state.define name result.type value, none)
-- ANCHOR_END: executeForm

/-- Run a batch with buffered outputs. Only a successful result exposes
its state and outputs to the caller. -/
def runProgram (initial : Program.State n) (program : Program n m) :
    Except ProgramError (Program.State m × List Program.Output) :=
  run initial program 1 []
where
  run {n m} (state : Program.State n) (program : Program n m) (formNumber : Nat)
      (outputs : List Program.Output) : Except ProgramError (Program.State m × List Program.Output) :=
    match program with
    | .nil => .ok (state, outputs.reverse)
    | .cons form rest =>
      match executeForm state form with
      | .error failure => .error ⟨formNumber, failure⟩
      | .ok (next, output) => run next rest (formNumber + 1) (output.toList ++ outputs)

end Tartlet.Implementation
