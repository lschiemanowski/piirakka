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

end PiirakkaBook
