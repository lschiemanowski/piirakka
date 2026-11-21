namespace Tartlet.Frontend

structure Position where
  line : Nat := 1
  column : Nat := 1
  deriving Repr, DecidableEq

structure SourceError where
  position : Position
  message : String
  deriving Repr

inductive SExpr where
  | atom (text : String) (position : Position)
  | list (items : List SExpr) (position : Position)
  deriving Repr

def SExpr.position : SExpr → Position
  | .atom _ position | .list _ position => position

private def canonicalAlias : String → String
  | "Pi" => "Π"
  | "Sigma" => "Σ"
  | "lambda" => "λ"
  | name => name

-- Match the whitespace accepted by the Python reference reader.
private def isWhitespace (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || (28 ≤ n && n ≤ 32) || n == 0x85 || n == 0xA0 ||
    n == 0x1680 || (0x2000 ≤ n && n ≤ 0x200A) || n == 0x2028 ||
    n == 0x2029 || n == 0x202F || n == 0x205F || n == 0x3000

private inductive Frame where
  | list (position : Position) (itemsRev : List SExpr)
  | quote (position : Position)

private structure ReaderState where
  frames : List Frame := []
  formsRev : List SExpr := []

private def accept (form : SExpr) (formsRev : List SExpr) : List Frame → ReaderState
  | [] => ⟨[], form :: formsRev⟩
  | .list position items :: rest => ⟨.list position (form :: items) :: rest, formsRev⟩
  | .quote position :: rest => accept (.list [.atom "quote" position, form] position) formsRev rest

private def flushAtom (state : ReaderState) (atomRev : List Char) (start : Position) : ReaderState :=
  match atomRev with
  | [] => state
  | _ => accept (.atom (canonicalAlias (String.ofList atomRev.reverse)) start) state.formsRev state.frames

inductive ReadStatus where
  | complete (forms : List SExpr)
  | incomplete (waiting : SourceError)

/-- Read a submission that may continue on another line. Apostrophes expand to
quote forms, and binder aliases are canonicalized even within quoted symbols. -/
def readSubmission (source : String) : Except SourceError ReadStatus := do
  let mut state : ReaderState := {}
  let mut position : Position := {}
  let mut atomStart : Position := {}
  let mut atomRev : List Char := []
  let mut inComment := false
  for char in ((source.replace "\r\n" "\n").replace "\r" "\n").toList do
    if inComment then
      if char == '\n' then inComment := false
    else if isWhitespace char || char == '(' || char == ')' || char == '\'' || char == ';' then
      state := flushAtom state atomRev atomStart
      atomRev := []
      match char with
      | '(' => state := { state with frames := .list position [] :: state.frames }
      | '\'' => state := { state with frames := .quote position :: state.frames }
      | ';' => inComment := true
      | ')' =>
        match state.frames with
        | .list opener items :: rest => state := accept (.list items.reverse opener) state.formsRev rest
        | _ => throw ⟨position, "unexpected ')'"⟩
      | _ => pure ()
    else
      if atomRev.isEmpty then atomStart := position
      atomRev := char :: atomRev
    position := if char == '\n' then ⟨position.line + 1, 1⟩ else ⟨position.line, position.column + 1⟩
  state := flushAtom state atomRev atomStart
  match state.frames with
  | [] => return .complete state.formsRev.reverse
  | .list opener _ :: _ => return .incomplete ⟨opener, "unclosed '('"⟩
  | .quote opener :: _ => return .incomplete ⟨opener, "expected a form after apostrophe"⟩

def readSExprs (source : String) : Except SourceError (List SExpr) := do
  match ← readSubmission source with
  | .complete forms => return forms
  | .incomplete error => throw error

end Tartlet.Frontend
