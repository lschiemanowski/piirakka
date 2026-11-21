import Tartlet.Frontend

open Tartlet.Frontend

private def usage : String :=
  "Usage: tartlet [FILE ...] | tartlet --repl\n" ++
    "With no arguments at a terminal, start the REPL. Use :load FILE or :quit.\n" ++
    "Files share a session. Use '-' or pipe input with no arguments to run a batch from stdin."

private def report (label : String) (error : SourceError) : IO Unit :=
  IO.eprintln s!"{label}:{error.position.line}:{error.position.column}: {error.message}"

private def publish (output : IO.FS.Stream) (label : String)
    (result : Except SourceError (Session × List String)) : IO (Option Session) := do
  match result with
  | .ok (next, results) =>
    for line in results do
      output.putStrLn line
    output.flush
    return some next
  | .error error =>
    report label error
    return none

private def runSource (output : IO.FS.Stream) (session : Session) (label : String)
    (read : IO String) : IO (Option Session) := do
  try
    publish output label (session.submit (← read))
  catch error =>
    IO.eprintln s!"{label}: {error}"
    return none

private def loadArgument? (line : String) : Option String := do
  let rest ← line.dropPrefix? ":load"
  if rest.isEmpty || rest.front?.any Char.isWhitespace then
    some rest.trimAscii.toString
  else
    none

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
    let command := line.trimAscii.toString
    if command == ":quit" then return 0
    if let some file := loadArgument? command then
      if pending.isSome then
        IO.eprintln "<repl>: finish the current submission before loading a file"
      else if file.isEmpty then
        IO.eprintln "<repl>: usage: :load FILE"
      else
        session := (← runSource output session file (IO.FS.readFile file)).getD session
      continue
    source := source ++ line
    match readSubmission source with
    | .ok (.incomplete waiting) =>
      pending := some waiting
      continue
    | .ok (.complete forms) => session := (← publish output "<repl>" (session.submitForms forms)).getD session
    | .error error => report "<repl>" error
    source := ""
    pending := none
  return 0

private def runFiles (args : List String) (input : IO.FS.Stream) : IO UInt32 := do
  let mut session := Session.empty
  let stdout ← IO.getStdout
  for file in (if args.isEmpty then ["-"] else args) do
    let label := if file == "-" then "<stdin>" else file
    let read := if file == "-" then input.readToEnd else IO.FS.readFile file
    let some next ← runSource stdout session label read | return 1
    session := next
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
