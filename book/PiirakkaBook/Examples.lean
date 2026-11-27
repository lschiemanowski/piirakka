import VersoManual
import Tartlet.Frontend

namespace PiirakkaBook

open Lean (Ident Name StrLit quote)
open Verso Doc Elab ArgParse
open Tartlet.Frontend (Session)

/-- The accumulated source of each named example session. A block that
    continues a session replays this source before submitting its own. -/
initialize exampleSessions : Lean.SimplePersistentEnvExtension (Name × String) (Lean.NameMap String) ←
  Lean.registerSimplePersistentEnvExtension {
    addEntryFn := fun sessions (name, source) => sessions.insert name source
    addImportedFn := fun modules =>
      modules.foldl (init := {}) fun sessions entries =>
        entries.foldl (init := sessions) fun sessions (name, source) => sessions.insert name source
  }

structure TartletExampleConfig where
  output : Option StrLit
  error : Option StrLit
  /-- Save the session reached by this block under the given name. -/
  name : Option Ident
  /-- Start from the session saved under the given name. -/
  after : Option Ident

meta instance : FromArgs TartletExampleConfig DocElabM where
  fromArgs := TartletExampleConfig.mk <$>
    .named `output .strLit true <*> .named `error .strLit true <*>
    .named `name .ident true <*> .named `after .ident true

/-- Run the fenced source and compare the printed output or error. The block
    starts from an empty session, or from the one named by `after`. Only the
    block's own results are shown. -/
@[code_block]
meta def tartlet : CodeBlockExpanderOf TartletExampleConfig
  | config, source => do
    let (prior, session) ← match config.after with
      | none => pure ("", Session.empty)
      | some earlier =>
        let some prior := (exampleSessions.getState (← Lean.getEnv)).find? earlier.getId
          | throwErrorAt earlier "Tartlet: no earlier block has (name := {earlier.getId})"
        match Session.empty.submit prior with
        | .ok (session, _) => pure (prior, session)
        | .error error => throwErrorAt earlier "Tartlet: replaying {earlier.getId} failed: {error.message}"
    let (label, actual) ←
      match config.output, config.error, session.submit source.getString with
      | some expected, none, .ok (_, outputs) => do
        let actual := String.intercalate "\n" outputs
        unless actual == expected.getString do
          throwErrorAt expected
            "Tartlet: expected output {repr expected.getString}, got {repr actual}"
        pure ("Output", actual)
      | none, some expected, .error error => do
        unless error.message == expected.getString do
          throwErrorAt expected
            "Tartlet: expected error {repr expected.getString}, got {repr error.message}"
        pure ("Rejected", error.message)
      | some _, none, .error error =>
        throwErrorAt source "Tartlet:{error.position.line}:{error.position.column}: {error.message}"
      | none, some expected, .ok _ =>
        throwErrorAt expected
          "Tartlet: expected error {repr expected.getString}, but the submission succeeded"
      | _, _, _ =>
        throwErrorAt source "Specify exactly one of (output := ...) and (error := ...)"
    if let some saved := config.name then
      if config.error.isSome then
        throwErrorAt saved "Tartlet: a rejected block leaves no session to name"
      Lean.modifyEnv (exampleSessions.addEntry · (saved.getId, prior ++ source.getString ++ "\n"))
    if actual.isEmpty then
      ``(Block.code $(quote source.getString))
    else
      ``(Block.concat #[
        Block.code $(quote source.getString),
        Block.para #[Inline.bold #[Inline.text $(quote label)]],
        Block.code $(quote (actual ++ "\n"))
      ])

/-- Write an expression the way it is typed in Lean at the type `Expr n`,
    with constructors in dot notation. -/
def showExpr (nested : Bool) : Tartlet.Semantics.Expr n → String
  | .var index => form nested ["var", toString index.val]
  | .universe level => form nested ["universe", toString level]
  | .the type body => form nested ["the", showExpr true type, showExpr true body]
  | .pi domain codomain => form nested ["pi", showExpr true domain, showExpr true codomain]
  | .lam body => form nested ["lam", showExpr true body]
  | .app function argument => form nested ["app", showExpr true function, showExpr true argument]
  | .sigma domain codomain => form nested ["sigma", showExpr true domain, showExpr true codomain]
  | .cons first second => form nested ["cons", showExpr true first, showExpr true second]
  | .car pair => form nested ["car", showExpr true pair]
  | .cdr pair => form nested ["cdr", showExpr true pair]
  | .nat => ".nat"
  | .zero => ".zero"
  | .add1 predecessor => form nested ["add1", showExpr true predecessor]
  | .indNat target motive base step _ =>
    form nested ["indNat", showExpr true target, showExpr true motive, showExpr true base,
      showExpr true step]
  | .eq type left right =>
    form nested ["eq", showExpr true type, showExpr true left, showExpr true right]
  | .same => ".same"
  | .replace proof motive base _ =>
    form nested ["replace", showExpr true proof, showExpr true motive, showExpr true base]
  | .trivial => ".trivial"
  | .sole => ".sole"
  | .absurd => ".absurd"
  | .indAbsurd target resultType _ =>
    form nested ["indAbsurd", showExpr true target, showExpr true resultType]
  | .atom => ".atom"
  | .quote symbol => form nested ["quote", s!"\"{symbol}\""]
where
  form (nested : Bool) (parts : List String) : String :=
    let text := "." ++ String.intercalate " " parts
    if nested then "(" ++ text ++ ")" else text

structure ResolvedConfig where
  expr : StrLit

meta instance : FromArgs ResolvedConfig DocElabM where
  fromArgs := ResolvedConfig.mk <$> .named `expr .strLit false

/-- Resolve the fenced closed expression with the frontend and show the
    resulting `Expr 0` in constructor notation. The `expr` argument states
    the expected result. -/
@[code_block]
meta def resolved : CodeBlockExpanderOf ResolvedConfig
  | config, source => do
    let form ← match Tartlet.Frontend.readSExprs source.getString with
      | .ok [form] => pure form
      | .ok _ => throwErrorAt source "Tartlet: expected exactly one expression"
      | .error error => throwErrorAt source "Tartlet: {error.message}"
    let expression ← match Tartlet.Frontend.resolveExpr (n := 0) Fin.elim0 form with
      | .ok expression => pure expression
      | .error error => throwErrorAt source "Tartlet: {error.message}"
    let actual := showExpr false expression
    unless actual == config.expr.getString do
      throwErrorAt config.expr "Tartlet: expected {repr config.expr.getString}, got {repr actual}"
    ``(Block.concat #[
      Block.code $(quote source.getString),
      Block.para #[Inline.bold #[Inline.text "As an Expr 0"]],
      Block.code $(quote (actual ++ "\n"))
    ])

end PiirakkaBook
