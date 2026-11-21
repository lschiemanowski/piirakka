import VersoManual
import Tartlet.Frontend

namespace PiirakkaBook

open Lean (StrLit quote)
open Verso Doc Elab ArgParse
open Tartlet.Frontend (Session)

structure TartletExampleConfig where
  output : Option StrLit
  error : Option StrLit

meta instance : FromArgs TartletExampleConfig DocElabM where
  fromArgs := TartletExampleConfig.mk <$>
    .named `output .strLit true <*> .named `error .strLit true

/-- Run the fenced source in a fresh session and compare the printed output or error. -/
@[code_block]
meta def tartlet : CodeBlockExpanderOf TartletExampleConfig
  | config, source => do
    let (label, actual) ←
      match config.output, config.error, Session.empty.submit source.getString with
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
    if actual.isEmpty then
      ``(Block.code $(quote source.getString))
    else
      ``(Block.concat #[
        Block.code $(quote source.getString),
        Block.para #[Inline.bold #[Inline.text $(quote label)]],
        Block.code $(quote (actual ++ "\n"))
      ])

end PiirakkaBook
