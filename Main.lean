import Tartlet.Frontend

open Tartlet.Frontend

private def usage : String :=
  "Usage: tartlet [FILE ...] | tartlet --repl\n" ++
    "With no arguments at a terminal, start the REPL. Type :quit to exit.\n" ++
    "Files share a session. Use '-' or pipe input with no arguments to run a batch from stdin."

private def report (label : String) (error : SourceError) : IO Unit :=
  IO.eprintln s!"{label}:{error.position.line}:{error.position.column}: {error.message}"

private def printResults (output : IO.FS.Stream) (results : List String) : IO Unit := do
  for line in results do
    output.putStrLn line
  output.flush

private def repl (input : IO.FS.Stream) (prompts : Bool) : IO UInt32 := do
  let output ← IO.getStdout
  let mut session := Session.empty
  let mut source := ""
  let mut pending : Option SourceError := none
  while true do
    if prompts then
      output.putStr (if pending.isSome then "... " else "tartlet> ")
      output.flush
    let line ← input.getLine
    if line.isEmpty then
      if let some error := pending then
        report "<repl>" error
        return 1
      return 0
    if line.trimAscii.toString == ":quit" then return 0
    source := source ++ line
    match readSubmission source with
    | .ok (.incomplete waiting) =>
      pending := some waiting
      continue
    | .ok (.complete forms) =>
      match session.submitForms forms with
      | .ok (next, results) =>
        session := next
        printResults output results
      | .error error => report "<repl>" error
    | .error error => report "<repl>" error
    source := ""
    pending := none
  return 0

private def runFiles (args : List String) (input : IO.FS.Stream) : IO UInt32 := do
  let mut session := Session.empty
  let stdout ← IO.getStdout
  for file in (if args.isEmpty then ["-"] else args) do
    let label := if file == "-" then "<stdin>" else file
    try
      let source ← if file == "-" then input.readToEnd else IO.FS.readFile file
      match session.submit source with
      | .ok (next, output) =>
        session := next
        printResults stdout output
      | .error error =>
        report label error
        return 1
    catch error =>
      IO.eprintln s!"{label}: {error}"
      return 1
  return 0

def main (args : List String) : IO UInt32 := do
  if args == ["--help"] || args == ["-h"] then
    IO.println usage
    return 0
  let input ← IO.getStdin
  let interactive ← input.isTty
  if args == ["--repl"] || (args.isEmpty && interactive) then
    try
      repl input interactive
    catch error =>
      IO.eprintln s!"<repl>: {error}"
      return 1
  else
    runFiles args input
