import Tartlet.Frontend

open Tartlet.Semantics Tartlet.Frontend

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def getResult (label : String) (result : Except SourceError α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error =>
    throw (IO.userError s!"{label}:{error.position.line}:{error.position.column}: {error.message}")

private def expectRejection (session : Session) (label source : String) : IO SourceError :=
  match session.submit source with
  | .error error => pure error
  | .ok (_, outputs) =>
    throw (IO.userError s!"{label} unexpectedly succeeded with {reprStr outputs}")

private def unaryNumeral (position : Position) : Nat → SExpr → SExpr
  | 0, term => term
  | value + 1, term => unaryNumeral position value (.list [.atom "add1" position, term] position)

-- The spec writes nested numerals as constructors. Unfold their display
-- sugar for structural comparison, preserving the symbols inside quotes.
private def expandNumerals : SExpr → SExpr
  | .atom name position =>
    match name.toNat? with
    | some value => unaryNumeral position value (.atom "zero" position)
    | none => .atom name position
  | .list (.atom "quote" _ :: rest) position => .list (.atom "quote" position :: rest) position
  | .list items position => .list (items.map expandNumerals) position

private def parseResult (names : Fin n → String) (source : String) : IO (Expr n) := do
  let result ← getResult source (readSExprs source)
  match result with
  -- A top-level decimal already resolves to the annotated normal form.
  | [.atom name position] => getResult source (resolveExpr names (.atom name position))
  | [form] => getResult source (resolveExpr names (expandNumerals form))
  | _ => throw (IO.userError s!"expected one result expression in {source}")

-- Comparing resolved syntax allows the printer to choose fresh binder names.
private def expectOutputs (session : Session) (label : String) (actual expected : List String) : IO Unit := do
  require (actual.length == expected.length)
    s!"{label} produced {reprStr actual}, expected {reprStr expected}"
  for (got, want) in actual.zip expected do
    let resolved ← parseResult session.2.names got
    let expected ← parseResult session.2.names want
    require (decide (resolved = expected)) s!"{label} produced {got}, expected {want}"

private def checkRoundTrip (session : Session) (label : String) (outputs : List String) : IO Unit := do
  let (sameSession, again) ← getResult label (session.submit (String.intercalate "\n" outputs))
  expectOutputs sameSession label again outputs

private def specExamples (document : String) : IO (List (List String)) := do
  let mut current : Option (List String) := none
  let mut examples := []
  for rawLine in document.splitOn "\n" do
    let line := rawLine.trimAscii.toString
    match current with
    | none =>
      if line == "```tartlet" then current := some []
    | some lines =>
      if line == "```" then
        examples := lines.reverse :: examples
        current := none
      else
        current := some (rawLine :: lines)
  require current.isNone "unclosed Tartlet code block in the language spec"
  return examples.reverse

private def checkSpec : IO Nat := do
  let blocks ← specExamples (← IO.FS.readFile "docs/language-spec.md")
  let mut count := 0
  let mut accepted := 0
  let mut rejected := 0
  for lines in blocks do
    count := count + 1
    let label := s!"spec example {count}"
    let source := String.intercalate "\n" lines
    let directives := lines.map (·.trimAscii.toString)
    let expected := directives.filterMap fun line =>
      (line.dropPrefix? "; expect:").map (·.trimAscii.toString)
    if directives.any (·.startsWith "; reject:") then
      require expected.isEmpty s!"{label} mixes acceptance and rejection expectations"
      let _ ← expectRejection Session.empty label source
      rejected := rejected + 1
    else
      require (!expected.isEmpty) s!"{label} must specify its expected output"
      let (session, outputs) ← getResult label (Session.empty.submit source)
      expectOutputs session label outputs expected
      checkRoundTrip session label outputs
      accepted := accepted + 1
  require (accepted > 0 && rejected > 0) "expected both accepting and rejecting examples in the spec"
  return count

private def checkSurface : IO Unit := do
  let (session, outputs) ← getResult "surface aliases" (Session.empty.submit
    "U0001; comment\r\n(the Atom 'Pi)\u00a0(the Atom (quote lambda))\n(the Atom '23)\n(the Atom 'U)\n002")
  expectOutputs session "surface aliases" outputs [
    "(the U2 U1)", "(the Atom (quote Π))", "(the Atom (quote λ))", "(the Atom (quote 23))",
    "(the Atom (quote U))", "(the Nat (add1 (add1 zero)))"]
  let hugeUniverse := "18446744073709551616"
  let (session, outputs) ← getResult "unbounded universes" (session.submit ("U" ++ hugeUniverse))
  expectOutputs session "unbounded universes" outputs [s!"(the U18446744073709551617 U{hugeUniverse})"]
  for source in ["(", ")", "'", "()", "(Nat)", "(the Nat)", "(quote (x))", "(define 2 Nat)",
      "(define U01 Nat)", "(the U0 (define x Nat))", "(Pi ((x Nat) (y Nat)) Nat)",
      "(define self self)", "(define before after) (define after Nat)", "(the (= Atom 'U 'U0) same)",
      "(ind-Nat zero (the (Pi ((n Trivial)) U0) (lambda (n) Nat)) zero (lambda (n) (lambda (ih) ih)))"] do
    let _ ← expectRejection Session.empty source source
  let names : Fin 1 → String := fun _ => "x1"
  let body : Term 1 := .lam (.var 1)
  let resolved ← parseResult names (printTerm names body)
  require (decide (resolved = body.eraseLevels)) "printing captured a free name"

private def checkDecimalOutput : IO Unit := do
  let (session, outputs) ← getResult "decimal output" (Session.empty.submit
    ("0\n(the Nat (add1 (add1 zero)))\n(the (= Nat 12 12) same)\n" ++
     "(the (Sigma ((n Nat)) Nat) (cons 12 34))\n" ++
     "(the (Pi ((n Nat)) Nat) (lambda (n) (add1 n)))\n(the Atom '12)"))
  let expected := ["0", "2", "(the (= Nat 12 12) same)", "(the (Sigma ((x0 Nat)) Nat) (cons 12 34))",
    "(the (Pi ((x0 Nat)) Nat) (lambda (x0) (add1 x0)))", "(the Atom (quote 12))"]
  require (outputs == expected) s!"unexpected decimal output: {reprStr outputs}"
  checkRoundTrip session "decimal output" outputs

private def checkShadowingAndEliminators : IO Unit := do
  let source := r#"
    (define x 2)
    (the (Pi ((x Nat)) (Pi ((y Trivial)) Nat))
      (lambda (x)
        ((the (Pi ((keep Nat)) (Pi ((x Trivial)) Nat))
           (lambda (keep) (lambda (x) keep)))
         x)))
    x
    (the (Pi ((p (= U0 Nat Nat))) U1)
      (lambda (p) (replace p (lambda (_) U1) U0)))
    (the (Pi ((p Absurd)) U1) (lambda (p) (ind-Absurd p U1)))
  "#
  let (session, outputs) ← getResult "shadowing and eliminators" (Session.empty.submit source)
  expectOutputs session "shadowing and eliminators" outputs [
    "(the (Pi ((x Nat)) (Pi ((y Trivial)) Nat)) (lambda (x) (lambda (y) x)))",
    "(the Nat (add1 (add1 zero)))",
    "(the (Pi ((p (= U0 Nat Nat))) U1) (lambda (p) (replace p (lambda (_) U1) U0)))",
    "(the (Pi ((p Absurd)) U1) (lambda (p) (ind-Absurd (the Absurd p) U1)))"]
  checkRoundTrip session "shadowing and eliminators" outputs

private def checkRollback : IO Unit := do
  let (session, outputs) ← getResult "initial definition" (Session.empty.submit "(define keep 1)\nkeep")
  expectOutputs session "initial definition" outputs ["(the Nat (add1 zero))"]
  let error ← expectRejection session "failed batch" "(define spare 2)\nspare\nzero"
  require (error.position.line == 3) "the batch must fail after buffering an earlier expression result"
  let _ ← expectRejection session "discarded definition" "spare"
  let _ ← expectRejection session "duplicate definition" "(define keep 2)"
  let (committed, outputs) ← getResult "after rollback" (session.submit "(define spare 2)\nkeep\nspare")
  expectOutputs committed "after rollback" outputs ["(the Nat (add1 zero))", "(the Nat (add1 (add1 zero)))"]

private def checkCli : IO Unit := do
  let stdinCli : IO.Process.SpawnArgs := { cmd := "lake", args := #["-q", "exe", "tartlet"] }
  let accepted ← IO.Process.output stdinCli (some "Nat\n")
  require (accepted.exitCode == 0 && accepted.stdout == "(the U0 Nat)\n")
    s!"CLI acceptance failed: {accepted.stderr}"
  IO.FS.withTempFile fun handle path => do
    handle.putStr "(define keep 1)\nkeep\n"
    handle.flush
    let sharedCli := { stdinCli with args := stdinCli.args ++ #[path.toString, "-"] }
    let initialOutput := "1\n"
    let accepted ← IO.Process.output sharedCli (some "keep\n")
    require (accepted.exitCode == 0 && accepted.stdout == initialOutput ++ initialOutput)
      s!"CLI did not share the session across submissions: {reprStr accepted.stdout} {accepted.stderr}"
    let rejected ← IO.Process.output sharedCli (some "(define spare keep)\nspare\nzero\n")
    require (rejected.exitCode == 1 && rejected.stdout == initialOutput && rejected.stderr.startsWith "<stdin>:3:1:")
      s!"CLI changed published output or missed the error: {reprStr rejected.stdout} {rejected.stderr}"

private def checkRepl : IO Unit := do
  let cli : IO.Process.SpawnArgs := { cmd := "lake", args := #["-q", "exe", "tartlet", "--repl"] }
  let script := String.intercalate "\n" [
    "(define keep", "  1) keep",
    "(define spare 2) spare (the Nat", "  sole)",
    "spare", ")", "keep",
    "(the Atom '", "  Pi)",
    "(define spare 3) spare", ":quit", "Nat", ""]
  let result ← IO.Process.output cli (some script)
  let expected := String.intercalate "\n" [
    "1", "1", "(the Atom (quote Π))", "3", ""]
  require (result.exitCode == 0 && result.stdout == expected)
    s!"REPL failed to complete multiline input or recover: {reprStr result.stdout} {result.stderr}"
  let errors := result.stderr.splitOn "\n"
  require (errors.length == 4 && result.stderr.contains "unexpected type or value" &&
    result.stderr.contains "unknown name 'spare'" && result.stderr.contains "unexpected ')'\n")
    s!"REPL missed an error: {result.stderr}"
  let incomplete ← IO.Process.output cli (some "(define spare 2) (the Nat\n")
  require (incomplete.exitCode == 1 && incomplete.stdout.isEmpty && incomplete.stderr.contains "unclosed '('")
    s!"REPL failed to report an unfinished submission at EOF: {incomplete.stderr}"

private def checkReplLoad : IO Unit := IO.FS.withTempDir fun directory => do
  let first := directory / "first file.tartlet"
  let failed := directory / "failed.tartlet"
  let missing := directory / "missing.tartlet"
  IO.FS.writeFile first "(define keep 1)\nkeep\n"
  IO.FS.writeFile failed "(define spare 2)\nspare\nzero\n"
  let script := String.intercalate "\n" [
    ":load", s!":load {missing}", s!":load {first}",
    s!":load {failed}", "spare", "(the Nat", s!":load {first}", "  keep)",
    "(define :loaded keep)", ":loaded", ":quit", ""]
  let cli : IO.Process.SpawnArgs := { cmd := "lake", args := #["-q", "exe", "tartlet", "--repl"] }
  let result ← IO.Process.output cli (some script)
  let expected := "1\n"
  require (result.exitCode == 0 && result.stdout == expected ++ expected ++ expected)
    s!"REPL load failed or leaked output: {reprStr result.stdout} {result.stderr}"
  require (result.stderr.contains "usage: :load FILE" && result.stderr.contains s!"{missing}:" &&
    result.stderr.contains s!"{failed}:3:1:" && result.stderr.contains "unknown name 'spare'" &&
    result.stderr.contains "finish the current submission")
    s!"REPL load missed an error: {result.stderr}"

def main : IO Unit := do
  let examples ← checkSpec
  checkSurface
  checkDecimalOutput
  checkShadowingAndEliminators
  checkRollback
  checkCli
  checkRepl
  checkReplLoad
  IO.println s!"Passed {examples} spec examples and frontend, round-trip, rollback, CLI, and REPL checks."
