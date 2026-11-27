import Illuminate
import Tartlet.Frontend
import Tartlet.Semantics.Program

/-!
# Diagrams for the book

The diagrams are Lean values, built with Illuminate, and the book shows
them through Verso's `diagram` code block.

* `closureFigure` draws a function value from the actual `Value`. The
  arrows are computed from the variables that occur in it.
* `relationMap` is laid out by hand. `checkRelationMap` compares its arrows
  with the constants that the definitions of `Tartlet/Semantics` mention,
  and the build fails when an arrow is drawn that the code does not have.
-/

namespace PiirakkaBook.Diagrams

open Illuminate
open Tartlet.Semantics

/-! ## Common pieces -/

/-- The font size of code in a diagram. -/
def codeSize : Float := 13

/-- The advance width of one character of the monospace font. -/
def charWidth : Float := 0.6 * codeSize

def ink : Color := rgb!"#222222"
def muted : Color := rgb!"#666666"
def line : Color := rgb!"#555555"
def paper : Color := rgb!"#ffffff"
def shade : Color := rgb!"#f1f1ec"
def slotColor : Color := rgb!"#1d5fbf"
def nameColor : Color := rgb!"#b3470d"

def code (text : String) (size : Float := codeSize) (color : Color := ink)
    (anchor : TextAnchor := .middle) : Diagram SVG :=
  Diagram.text text
    { fontFamily := "monospace", fontSize := size, color, anchor }

def prose (text : String) (size : Float := 12) (color : Color := muted)
    (anchor : TextAnchor := .middle) (bold : Bool := false) : Diagram SVG :=
  Diagram.text text
    { fontFamily := "sans-serif", fontSize := size, color, anchor, bold }

/-- Draw the diagrams of a list at one origin, the later ones on top. -/
def stack (diagrams : List (Diagram SVG)) : Diagram SVG :=
  diagrams.foldl (fun below above => Diagram.atop above below) .empty

def placed (x y : Float) (diagram : Diagram SVG) : Diagram SVG :=
  diagram.translate x y

def box (width height : Float) (fill : Color := paper)
    (stroke : Stroke := { color := line, width := 1 }) : Diagram SVG :=
  Diagram.roundedRect width height 4 (fill := fill) (stroke := stroke)

def arrow (fromX fromY toX toY : Float) (color : Color := line)
    (diagram : Diagram SVG) (dash : StrokeDash := .solid) : Diagram SVG :=
  diagram.connect' ⟨fromX, fromY⟩ ⟨toX, toY⟩
    { point := .anonymous }
    { point := .anonymous, arrowhead := some { type := .stealth } }
    (stroke := { color, width := 1.3, dash })

/-- An arrow that leaves and arrives at the given angles. -/
def bentArrow (fromX fromY toX toY leave arrive pull : Float)
    (color : Color := line) (diagram : Diagram SVG) : Diagram SVG :=
  diagram.connect' ⟨fromX, fromY⟩ ⟨toX, toY⟩
    { point := .anonymous, angle := some leave, pull }
    { point := .anonymous, angle := some arrive, pull,
      arrowhead := some { type := .stealth } }
    (stroke := { color, width := 1.3 })

/-! ## Text with marked variables -/

/-- A line of code, with the positions of the variables that the figure
    draws arrows from. An entry of `marks` is the index that the arrow goes
    to and the offset of the variable in the text. -/
structure Piece where
  text : String := ""
  marks : Array (Nat × Nat) := #[]
  deriving Inhabited

instance : Append Piece where
  append left right :=
    { text := left.text ++ right.text
      marks := left.marks ++
        right.marks.map fun (target, offset) =>
          (target, offset + left.text.length) }

def Piece.plain (text : String) : Piece := { text }

def Piece.variable (shown target : Nat) : Piece :=
  { text := s!".var {shown}", marks := #[(target, 0)] }

def Piece.wrap (piece : Piece) : Piece :=
  if piece.text.contains ' ' then .plain "(" ++ piece ++ .plain ")" else piece

def Piece.apply (head : String) (arguments : List Piece) : Piece :=
  arguments.foldl (fun sofar argument => sofar ++ .plain " " ++ argument.wrap)
    (.plain head)

/-- The text of a term. A variable that refers to a binder inside the
    term is not marked. A variable that refers past them is marked with
    the slot of the environment that it stands for. -/
def termPiece (depth : Nat) : Syntax Level n → Piece
  | .var index =>
    if index.val < depth then .plain s!".var {index.val}"
    else .variable index.val (index.val - depth)
  | .universe level => .apply ".universe" [.plain (toString level)]
  | .the type body => .apply ".the" [termPiece depth type, termPiece depth body]
  | .pi domain codomain =>
    .apply ".pi" [termPiece depth domain, termPiece (depth + 1) codomain]
  | .lam body => .apply ".lam" [termPiece (depth + 1) body]
  | .app function argument =>
    .apply ".app" [termPiece depth function, termPiece depth argument]
  | .sigma domain codomain =>
    .apply ".sigma" [termPiece depth domain, termPiece (depth + 1) codomain]
  | .cons first second =>
    .apply ".cons" [termPiece depth first, termPiece depth second]
  | .car pair => .apply ".car" [termPiece depth pair]
  | .cdr pair => .apply ".cdr" [termPiece depth pair]
  | .nat => .plain ".nat"
  | .zero => .plain ".zero"
  | .add1 predecessor => .apply ".add1" [termPiece depth predecessor]
  | .eq type left right =>
    .apply ".eq" [termPiece depth type, termPiece depth left, termPiece depth right]
  | .same => .plain ".same"
  | .trivial => .plain ".trivial"
  | .sole => .plain ".sole"
  | .absurd => .plain ".absurd"
  | .atom => .plain ".atom"
  | .quote symbol => .apply ".quote" [.plain s!"\"{symbol}\""]
  | .indNat target motive base step _ =>
    .apply ".indNat" [termPiece depth target, termPiece depth motive,
      termPiece depth base, termPiece depth step]
  | .replace proof motive base _ =>
    .apply ".replace" [termPiece depth proof, termPiece depth motive,
      termPiece depth base]
  | .indAbsurd target resultType _ =>
    .apply ".indAbsurd" [termPiece depth target, termPiece depth resultType]

mutual
  /-- The text of a value. Its neutral variables are marked with the name
      in scope that they stand for. A closure inside it is not written out. -/
  partial def valuePiece : Value n → Piece
    | .universe level => .apply ".universe" [.plain (toString level)]
    | .pi domain _ => .apply ".pi" [valuePiece domain, .plain "…"]
    | .lam _ => .apply ".lam" [.plain "…"]
    | .sigma domain _ => .apply ".sigma" [valuePiece domain, .plain "…"]
    | .pair first second => .apply ".pair" [valuePiece first, valuePiece second]
    | .nat => .plain ".nat"
    | .zero => .plain ".zero"
    | .add1 predecessor => .apply ".add1" [valuePiece predecessor]
    | .eq type left right =>
      .apply ".eq" [valuePiece type, valuePiece left, valuePiece right]
    | .same => .plain ".same"
    | .trivial => .plain ".trivial"
    | .sole => .plain ".sole"
    | .absurd => .plain ".absurd"
    | .atom => .plain ".atom"
    | .quote symbol => .apply ".quote" [.plain s!"\"{symbol}\""]
    | .neutral type computation =>
      .apply ".neutral" [valuePiece type, neutralPiece computation]

  partial def neutralPiece : Neutral n → Piece
    | .var index => .variable index.val index.val
    | .app function argument =>
      .apply ".app" [neutralPiece function, valuePiece argument.value]
    | .car pair => .apply ".car" [neutralPiece pair]
    | .cdr pair => .apply ".cdr" [neutralPiece pair]
    | .indNat target .. => .apply ".indNat" [neutralPiece target, .plain "…"]
    | .replace proof .. => .apply ".replace" [neutralPiece proof, .plain "…"]
    | .indAbsurd target .. =>
      .apply ".indAbsurd" [neutralPiece target, .plain "…"]
end

/-- The values of an environment, the one for index `0` first. -/
def slotValues : Environment n m → List (Value n)
  | .empty => []
  | .extend prior value => value :: slotValues prior

/-! ## The figure of a closure -/

/-- A box of the figure: its centre, its width, and its marked text. -/
structure Cell where
  x : Float
  width : Float
  piece : Piece

def Cell.markX (cell : Cell) (offset : Nat) : Float :=
  let length := cell.piece.text.length.toFloat
  cell.x + (offset.toFloat + 3 - length / 2) * charWidth

/-- Lay boxes out in a row, centred on `0`, and return them with the
    total width of the row. -/
def layoutRow (gap minWidth : Float) (pieces : List Piece) : List Cell × Float :=
  let widths := pieces.map fun piece =>
    max minWidth (piece.text.length.toFloat * charWidth + 24)
  let total := widths.foldl (· + ·) 0 + gap * (widths.length.toFloat - 1)
  let (cells, _) := (pieces.zip widths).foldl
    (fun (cells, left) (piece, width) =>
      (cells ++ [{ x := left + width / 2, width, piece : Cell }], left + width + gap))
    (([] : List Cell), -total / 2)
  (cells, total)

def indexBadge (cell : Cell) (y height : Float) (index : Nat) : Diagram SVG :=
  placed (cell.x - cell.width / 2 + 8) (y + height / 2 - 9)
    (prose (toString index) (size := 9.5))

/--
The figure of a function value `.lam (.syntax environment body)` in a scope
with the given names, the name with index `0` first.

A blue arrow goes from each variable of the body to the slot that it refers
to. Slot `0` is the argument. An orange arrow goes from each neutral
variable in a stored value to the name in scope that it stands for.
-/
def closureFigure (names : List String) (value : Value n)
    (showLabels : Bool := true) : Diagram SVG :=
  match value with
  | .lam (.syntax environment body) =>
    let stored := (slotValues environment).map valuePiece
    let bodyPiece := termPiece 0 body
    let scopeY : Float := 108
    let slotY : Float := 24
    let bodyY : Float := -52
    let scopeHeight : Float := 30
    let slotHeight : Float := 40
    let (slots, slotsWidth) :=
      layoutRow 14 104 (Piece.plain "the argument" :: stored)
    let (scope, scopeWidth) := layoutRow 14 56 (names.map Piece.plain)
    let bodyCell : Cell :=
      { x := 0, piece := bodyPiece
        width := max 104 (bodyPiece.text.length.toFloat * charWidth + 24) }
    let inner := max slotsWidth (max scopeWidth bodyCell.width)
    let left := -inner / 2 - 22
    let frame :=
      placed 0 ((slotY + slotHeight / 2 + bodyY - 22) / 2 + 6)
        (box (inner + 44) (slotY + slotHeight / 2 - (bodyY - 22) + 34)
          (fill := shade) (stroke := { color := line, width := 1 }))
    let scopeBoxes := scope.zipIdx.map fun (cell, index) =>
      stack [
        placed cell.x scopeY (box cell.width scopeHeight),
        placed cell.x (scopeY - 3) (code cell.piece.text),
        indexBadge cell scopeY scopeHeight index]
    let slotBoxes := slots.zipIdx.map fun (cell, index) =>
      if index == 0 then
        stack [
          placed cell.x slotY
            (box cell.width slotHeight
              (stroke := { color := line, width := 1, dash := .dashed })),
          placed cell.x (slotY - 4) (prose cell.piece.text (size := 11.5)),
          indexBadge cell slotY slotHeight index]
      else
        stack [
          placed cell.x slotY (box cell.width slotHeight),
          placed cell.x (slotY - 4) (code cell.piece.text),
          indexBadge cell slotY slotHeight index]
    let bodyBox :=
      stack [
        placed 0 bodyY (box bodyCell.width 30),
        placed 0 bodyY (code bodyPiece.text)]
    let closureLabel :=
      placed (left + 8) (slotY + slotHeight / 2 + 12)
        (prose "closure" (size := 10.5) (anchor := .start))
    let labels :=
      if showLabels then stack [
        closureLabel,
        placed (left - 12) scopeY
          (prose s!"names in scope (n = {names.length})" (anchor := .end)),
        placed (left - 12) slotY
          (prose s!"the argument, and m = {stored.length} stored"
            (anchor := .end)),
        placed (left - 12) bodyY
          (prose "body : Term (m + 1)" (anchor := .end))]
      else closureLabel
    let base := stack ([frame, labels, bodyBox] ++ scopeBoxes ++ slotBoxes)
    let withSlotArrows := bodyPiece.marks.foldl
      (fun diagram (target, offset) =>
        match slots[target]? with
        | some slot =>
          arrow (bodyCell.markX offset) (bodyY + 15) slot.x
            (slotY - slotHeight / 2 - 2) slotColor diagram
        | none => diagram)
      base
    let withNameArrows := (slots.drop 1).foldl
      (fun diagram slot =>
        slot.piece.marks.foldl
          (fun diagram (target, offset) =>
            match scope[target]? with
            | some name =>
              arrow (slot.markX offset) (slotY + 6) name.x
                (scopeY - scopeHeight / 2 - 2) nameColor diagram
            | none => diagram)
          diagram)
      withSlotArrows
    withNameArrows
  | _ => prose "not a function value"

/-- The key that explains the two colours of arrow in `closureFigure`. -/
def closureKey : Diagram SVG :=
  let entry (y : Float) (color : Color) (text : String) (diagram : Diagram SVG) :=
    arrow (-150) y (-118) y color
      (stack [diagram, placed (-108) y (prose text (size := 11.5) (anchor := .start))])
  entry 9 slotColor "a variable of the body refers to a slot"
    (entry (-9) nameColor "a neutral variable refers to a name in scope"
      (placed 0 0 (Diagram.rect 420 40 (fill := Fill.none)
        (stroke := { color := paper, width := 0 }))))

/-- A closure figure with its key underneath. -/
def closureWithKey (names : List String) (value : Value n) : Diagram SVG :=
  Diagram.vsep 14 [closureFigure names value, closureKey]

/-- A function value before and after `Value.weaken`. The second figure is
    drawn from the value that `weaken` returns. -/
def weakenFigure (names : List String) (fresh : String) (value : Value n) :
    Diagram SVG :=
  let step :=
    arrow (-26) 24 26 24 line
      (stack [
        placed 0 24 (Diagram.rect 64 60 (fill := Fill.none)
          (stroke := { color := paper, width := 0 })),
        placed 0 40 (code "weaken" (size := 12))])
  Diagram.vsep 14 [
    Diagram.hsep 6 [
      closureFigure names value,
      step,
      closureFigure (fresh :: names) value.weaken (showLabels := false)],
    closureKey]

/-! ## The map of the relations -/

/-- A box of the map: a section of the chapter and the definitions in it. -/
structure Group where
  key : String
  title : String
  shown : List String
  definitions : List Lean.Name
  x : Float
  y : Float
  width : Float
  height : Float

def groups : List Group := [
  { key := "typing", title := "2.7  Typing"
    shown := ["Synthesizes · Checks · FormsType · FormsFamily"]
    definitions := [``Synthesizes, ``Checks, ``FormsType, ``FormsFamily,
      ``SemanticContext.bind, ``SemanticContext.define]
    x := 234, y := 205, width := 468, height := 54 },
  { key := "readBack", title := "2.6  Read-back and conversion"
    shown := ["ReadsType · ReadsTerm · ReadsNeutral", "TypesAgree · ValuesAgree"]
    definitions := [``ReadsType, ``ReadsTerm, ``ReadsNeutral,
      ``Conversion.TypesAgree, ``Conversion.ValuesAgree, ``NormalEq]
    x := 234, y := 108, width := 290, height := 66 },
  { key := "evaluation", title := "2.4  Evaluation"
    shown := ["Evaluates · Applies · Inducts · …"]
    definitions := [``Evaluates, ``Applies, ``Inducts, ``Transports,
      ``ProjectsFirst, ``ProjectsSecond, ``AppliesClosure]
    x := 145, y := 14, width := 290, height := 54 },
  { key := "scopes", title := "2.5  Scopes"
    shown := ["weaken · freshNeutral"]
    definitions := [``Value.weaken, ``Closure.weaken, ``Environment.weaken,
      ``Value.freshNeutral]
    x := 384, y := 14, width := 168, height := 54 },
  { key := "programs", title := "2.9  Programs"
    shown := ["Completes", "Runs", "Executes", "NormalizesExpr"]
    definitions := [``Submission.Completes, ``Program.Runs, ``Form.Executes,
      ``NormalizesExpr]
    x := -100, y := 110, width := 126, height := 112 },
  { key := "contexts", title := "2.8  Contexts"
    shown := ["WellFormed", "ValidType"]
    definitions := [``SemanticContext.WellFormed, ``ValidType,
      ``Context.WellFormed]
    x := 566, y := 205, width := 116, height := 70 }]

/-- The arrows of the map. `(a, b)` says that a definition of group `a`
    mentions a definition of group `b`. -/
def drawnEdges : List (String × String) := [
  ("typing", "readBack"), ("typing", "evaluation"), ("typing", "scopes"),
  ("readBack", "evaluation"), ("readBack", "scopes"),
  ("contexts", "typing"),
  ("programs", "typing"), ("programs", "readBack"), ("programs", "evaluation")]

def groupBox (group : Group) : Diagram SVG :=
  let top := group.y + group.height / 2
  let lines := group.shown.zipIdx.map fun (text, index) =>
    placed group.x (top - 33 - 16 * index.toFloat) (code text (size := 12))
  stack ([
    placed group.x group.y (box group.width group.height),
    placed group.x (top - 13)
      (prose group.title (size := 12.5) (color := ink) (bold := true))] ++ lines)

def badge (x y : Float) (number : Nat) : Diagram SVG :=
  stack [
    placed x y (Diagram.circle 8 (fill := paper) (stroke := { color := line, width := 1 })),
    placed x y (prose (toString number) (size := 10.5) (color := ink))]

/-- The data types that every relation of the map is about. -/
def dataRow : Diagram SVG :=
  let cell (x width : Float) (title text : String) :=
    stack [
      placed x (-86) (box width 50 (fill := shade)),
      placed x (-74) (prose title (size := 12.5) (color := ink) (bold := true)),
      placed x (-94) (code text (size := 12))]
  stack [
    cell 145 290 "2.3  Values" "Value · Closure · Environment · Neutral",
    cell 384 168 "2.2  Syntax" "Expr · Term",
    placed 234 (-46) (prose "all of them are relations between these data types" (size := 11.5))]

def relationMap : Diagram SVG :=
  let boxes := stack (dataRow :: groups.map groupBox)
  let brace :=
    placed (-18) 110
      (Diagram.curlyBrace 244 (depth := 12) (angle := pi)
        (stroke := { color := line, width := 1 }))
  let arrows :=
    boxes
      |> arrow 234 178 234 143 line
      |> arrow 40 178 40 43 line
      |> arrow 428 178 428 43 line
      |> arrow 160 75 160 43 line
      |> arrow 340 75 340 43 line
      |> arrow 508 205 470 205 line
      |> arrow (-37) 110 (-29) 110 line
  stack [arrows, brace,
    badge 234 161 1, badge 40 110 2, badge 428 110 3,
    badge 160 59 4, badge 340 59 5, badge 489 205 6]

/-! ## Variables and their binders -/

/-- The text of an expression in constructor notation, with an arc for each
    variable: the position of the variable and of the binder it refers to. -/
structure BindingText where
  text : String := ""
  arcs : Array (Float × Float) := #[]

abbrev BindingM := StateM BindingText

def write (text : String) : BindingM Unit :=
  modify fun state => { state with text := state.text ++ text }

def position : BindingM Float := return (← get).text.length.toFloat

/-- `binders` holds the positions of the enclosing binders, the nearest
    one first, so that the index of a variable selects its binder. -/
partial def bindingText (binders : List Float) (nested : Bool) :
    Syntax Level n → BindingM Unit
  | .var index => do
    if nested then write "("
    let start ← position
    write s!".var {index.val}"
    if nested then write ")"
    if let some binder := binders[index.val]? then
      modify fun state => { state with arcs := state.arcs.push (start + 3, binder) }
  | .lam body => do
    if nested then write "("
    let start ← position
    write ".lam "
    bindingText ((start + 2) :: binders) true body
    if nested then write ")"
  | .pi domain codomain => binder ".pi" domain codomain
  | .sigma domain codomain => binder ".sigma" domain codomain
  | .universe level => form "universe" [write (toString level)]
  | .the type body => form "the" [go type, go body]
  | .app function argument => form "app" [go function, go argument]
  | .cons first second => form "cons" [go first, go second]
  | .car pair => form "car" [go pair]
  | .cdr pair => form "cdr" [go pair]
  | .nat => write ".nat"
  | .zero => write ".zero"
  | .add1 predecessor => form "add1" [go predecessor]
  | .eq type left right => form "eq" [go type, go left, go right]
  | .same => write ".same"
  | .trivial => write ".trivial"
  | .sole => write ".sole"
  | .absurd => write ".absurd"
  | .atom => write ".atom"
  | .quote symbol => form "quote" [write s!"\"{symbol}\""]
  | .indNat target motive base step _ =>
    form "indNat" [go target, go motive, go base, go step]
  | .replace proof motive base _ => form "replace" [go proof, go motive, go base]
  | .indAbsurd target resultType _ => form "indAbsurd" [go target, go resultType]
where
  go {k : Nat} (expression : Syntax Level k) : BindingM Unit :=
    bindingText binders true expression
  form (head : String) (parts : List (BindingM Unit)) : BindingM Unit := do
    if nested then write "("
    write ("." ++ head)
    for part in parts do
      write " "
      part
    if nested then write ")"
  binder {k : Nat} (head : String) (domain : Syntax Level k)
      (codomain : Syntax Level (k + 1)) : BindingM Unit := do
    if nested then write "("
    let start ← position
    write (head ++ " ")
    bindingText binders true domain
    write " "
    bindingText ((start + head.length.toFloat / 2) :: binders) true codomain
    if nested then write ")"

/-- Read and resolve a closed expression with the frontend of the interpreter. -/
def resolveClosed (source : String) : Except String (Expr 0) :=
  match Tartlet.Frontend.readSExprs source with
  | .ok [form] =>
    match Tartlet.Frontend.resolveExpr (n := 0) Fin.elim0 form with
    | .ok expression => .ok expression
    | .error error => .error error.message
  | .ok _ => .error "expected exactly one expression"
  | .error error => .error error.message

def bindingColor : Color := rgb!"#0f766e"

/-- One expression: its source, and under it the resolved form with an arc
    from each variable to its binder. -/
def bindingRow (source : String) : Diagram SVG :=
  match resolveClosed source with
  | .error message => prose s!"{source}: {message}"
  | .ok expression =>
    let (_, result) := (bindingText [] false expression).run {}
    let length := result.text.length.toFloat
    let xOf (offset : Float) : Float := (offset - length / 2) * charWidth
    let base := stack [
      placed 0 0 (code result.text),
      placed 0 (-24) (code source (size := 12) (color := muted)),
      placed 0 (-8) (Diagram.rect (length * charWidth + 20) 56 (fill := Fill.none)
        (stroke := { color := paper, width := 0 }))]
    result.arcs.foldl
      (fun diagram (occurrence, binder) =>
        -- A longer arc is higher, but not in proportion to its length.
        let distance := (xOf occurrence - xOf binder).abs
        let pull := (16 + 0.1 * distance) / (0.66 * max distance 1)
        bentArrow (xOf occurrence) 10 (xOf binder) 10
          (pi / 2 + 0.5) (-(pi / 2) - 0.5) pull bindingColor diagram)
      base

/-- Expressions with an arc from each variable to its binder. -/
def bindingFigure (sources : List String) : Diagram SVG :=
  Diagram.vsep 26 (sources.map bindingRow)

/-! ## The life of an expression -/

/-- The stages that an expression goes through, with `(identity zero)` as
    the example. The section on programs proves the example. -/
def expressionLife : Diagram SVG :=
  let rows : List (Diagram SVG × Diagram SVG) := [
    (prose "text" (size := 12.5) (color := ink),
      code "(identity zero)" (anchor := .start)),
    (code "Expr n",
      code ".app (.var 0) .zero" (anchor := .start)),
    (code "Term n",
      stack [
        code ".app (.var 0) .zero" (anchor := .start),
        placed (19 * charWidth + 12) 0
          (prose "with the type" (size := 11.5) (anchor := .start)),
        placed (19 * charWidth + 96) 0 (code ".nat" (anchor := .start))]),
    (code "Value n",
      code ".zero" (anchor := .start)),
    (code "Term n",
      stack [
        code ".the .nat .zero" (anchor := .start),
        placed (15 * charWidth + 12) 0
          (prose "the normal form" (size := 11.5) (anchor := .start))]),
    (prose "text" (size := 12.5) (color := ink),
      code "0" (anchor := .start))]
  let rowY (index : Nat) : Float := -(index.toFloat * 68)
  let cells := rows.zipIdx.map fun ((stage, sample), index) =>
    stack [
      placed 0 (rowY index) (box 110 32),
      placed 0 (rowY index) stage,
      placed 84 (rowY index) sample]
  let steps : List (String × Bool) := [
    ("reader and resolver, in the frontend", true),
    ("Synthesizes · 2.7", false),
    ("Evaluates · 2.4", false),
    ("ReadsTerm and ReadsType · 2.6", false),
    ("printer, in the frontend", true)]
  let labels := steps.zipIdx.map fun ((text, outside), index) =>
    placed 14 (rowY index - 34)
      (if outside then prose text (size := 11.5) (anchor := .start)
       else code text (size := 12) (anchor := .start))
  let base := stack (cells ++ labels)
  let withArrows := steps.zipIdx.foldl
    (fun diagram ((_, outside), index) =>
      arrow 0 (rowY index - 17) 0 (rowY (index + 1) + 18) line diagram
        (dash := if outside then .dashed else .solid))
    base
  let brace :=
    placed (-66) (rowY 1 + rowY 4 |> (· / 2))
      (Diagram.curlyBrace (rowY 1 - rowY 4 + 34) (depth := 12) (angle := pi)
        (stroke := { color := line, width := 1 }))
  stack [
    placed 90 (rowY 5 / 2) (Diagram.rect 580 (-(rowY 5) + 40) (fill := Fill.none)
      (stroke := { color := paper, width := 0 })),
    withArrows, brace,
    placed (-84) ((rowY 1 + rowY 4) / 2 + 9)
      (code "NormalizesExpr" (size := 12) (anchor := .end)),
    placed (-84) ((rowY 1 + rowY 4) / 2 - 9)
      (prose "2.9" (size := 11.5) (anchor := .end))]

/-! ## The four typing relations -/

/-- `(a, b, rules)`: the constructors `rules` of the relation `a` have a
    premise that is a statement of the relation `b`. -/
def typingModeEdges : List (String × String × List String) := [
  ("Synthesizes", "Synthesizes", ["app", "car", "cdr", "replace"]),
  ("Synthesizes", "Checks", ["ann", "app", "eq", "indNat", "replace", "indAbsurd"]),
  ("Synthesizes", "FormsType", ["ann", "pi", "sigma", "eq", "indAbsurd"]),
  ("Synthesizes", "FormsFamily", ["indNat", "replace"]),
  ("Checks", "Synthesizes", ["conv"]),
  ("Checks", "Checks", ["lam", "cons", "add1"]),
  ("FormsType", "Synthesizes", ["type"]),
  ("FormsFamily", "Synthesizes", ["synth"]),
  ("FormsFamily", "FormsType", ["lam"])]

def rulesOf (source target : String) : List String :=
  match typingModeEdges.find? fun (a, b, _) => a == source && b == target with
  | some (_, _, rules) => rules
  | none => []

partial def ruleLines (rules : List String) (perLine : Nat) : List String :=
  if perLine == 0 || rules.isEmpty then []
  else " · ".intercalate (rules.take perLine) :: ruleLines (rules.drop perLine) perLine

/-- Lines of rule names. `x`, `y` is the place of the first line. -/
def ruleLabel (x y : Float) (rules : List String) (perLine : Nat)
    (anchor : TextAnchor := .middle) : Diagram SVG :=
  stack ((ruleLines rules perLine).zipIdx.map fun (text, index) =>
    placed x (y - 14 * index.toFloat) (code text (size := 11) (anchor := anchor)))

def typingModes : Diagram SVG :=
  let node (x y : Float) (name judgment : String) :=
    stack [
      placed x y (box 170 50),
      placed x (y + 9) (code name (size := 12.5)),
      placed x (y - 11) (prose judgment (size := 11.5))]
  let nodes := stack [
    node (-170) 0 "Synthesizes" "Γ ⊢ e ⇒ A",
    node 190 0 "Checks" "Γ ⊢ e ⇐ A",
    node (-170) 150 "FormsType" "Γ ⊢ A typeᵢ",
    node 190 150 "FormsFamily" "Γ ⊢ M familyᵢ(A)"]
  let edges :=
    nodes
      -- Checks → Synthesizes and back
      |> arrow 104 8 (-84) 8 line
      |> arrow (-84) (-8) 104 (-8) line
      -- Synthesizes → FormsType and back
      |> arrow (-182) 26 (-182) 124 line
      |> arrow (-158) 124 (-158) 26 line
      -- FormsFamily → FormsType
      |> arrow 104 150 (-84) 150 line
      -- Synthesizes → FormsFamily and back
      |> arrow (-84) 22 104 122 line
      |> arrow 104 136 (-84) 36 line
      -- the two relations that have premises of their own kind
      |> bentArrow (-196) (-26) (-144) (-26) (-(pi / 2) - 0.5) (pi / 2 - 0.5) 1.1 line
      |> bentArrow 164 (-26) 216 (-26) (-(pi / 2) - 0.5) (pi / 2 - 0.5) 1.1 line
  stack [
    placed (-25) 45 (Diagram.rect 640 290 (fill := Fill.none)
      (stroke := { color := paper, width := 0 })),
    edges,
    ruleLabel 10 21 (rulesOf "Checks" "Synthesizes") 3,
    ruleLabel 10 (-23) (rulesOf "Synthesizes" "Checks") 3,
    ruleLabel (-192) 88 (rulesOf "Synthesizes" "FormsType") 3 (anchor := .end),
    ruleLabel (-148) 75 (rulesOf "FormsType" "Synthesizes") 3 (anchor := .start),
    ruleLabel 10 163 (rulesOf "FormsFamily" "FormsType") 3,
    ruleLabel 62 113 (rulesOf "FormsFamily" "Synthesizes") 3 (anchor := .end),
    ruleLabel 28 52 (rulesOf "Synthesizes" "FormsFamily") 3 (anchor := .start),
    ruleLabel (-170) (-78) (rulesOf "Synthesizes" "Synthesizes") 4,
    ruleLabel 190 (-78) (rulesOf "Checks" "Checks") 3]

/-! ## Checking the map against the code -/

open Lean in
/-- The constants that the definition of `name` mentions. For an inductive
    type these are the constants in the types of its constructors. -/
def mentioned (env : Environment) (name : Name) : NameSet :=
  match env.find? name with
  | some (.inductInfo info) =>
    info.ctors.foldl (init := {}) fun sofar constructor =>
      match env.find? constructor with
      | some constructorInfo =>
        constructorInfo.type.getUsedConstantsAsSet.foldl (·.insert ·) sofar
      | none => sofar
  | some info => info.getUsedConstantsAsSet
  | none => {}

open Lean in
/-- The pairs of groups in which a definition of the first mentions a
    definition of the second. -/
def actualEdges (env : Environment) : List (String × String) := Id.run do
  let mut edges := []
  for source in groups do
    for target in groups do
      if source.key != target.key then
        let uses := source.definitions.any fun name =>
          let used := mentioned env name
          target.definitions.any used.contains
        if uses then edges := edges ++ [(source.key, target.key)]
  return edges

open Lean Elab Command in
/-- Fail when the map has an arrow that the code does not have, and report
    the dependencies of the code that the map does not draw. -/
elab "#check_relation_map" : command => do
  let env ← getEnv
  for group in groups do
    for name in group.definitions do
      unless env.contains name do
        throwError "the map names {name}, which does not exist"
  let actual := actualEdges env
  let invented := drawnEdges.filter (!actual.contains ·)
  unless invented.isEmpty do
    throwError "the map draws arrows that the code does not have: {invented}"
  let undrawn := actual.filter (!drawnEdges.contains ·)
  logInfo m!"dependencies that the map does not draw: {undrawn}"

#check_relation_map

open Lean in
def typingRelations : List Name :=
  [``Synthesizes, ``Checks, ``FormsType, ``FormsFamily]

open Lean in
/-- The typing relations of which the premises of a constructor are statements. -/
partial def premiseRelations (type : Lean.Expr) : List Name :=
  match type with
  | .forallE _ domain body _ =>
    let head := domain.getAppFn
    (if head.isConst && typingRelations.contains head.constName! then
      [head.constName!] else []) ++ premiseRelations body
  | _ => []

open Lean Elab Command in
/-- Fail when `typingModeEdges` differs from what the constructors of the
    four typing relations say. -/
elab "#check_typing_modes" : command => do
  let env ← getEnv
  let mut actual : List (String × String × List String) := []
  for source in typingRelations do
    let some (.inductInfo info) := env.find? source
      | throwError "{source} is not an inductive type"
    for target in typingRelations do
      let rules := info.ctors.filter fun constructor =>
        match env.find? constructor with
        | some constructorInfo => (premiseRelations constructorInfo.type).contains target
        | none => false
      unless rules.isEmpty do
        actual := actual ++
          [(source.getString!, target.getString!, rules.map (·.getString!))]
  unless actual == typingModeEdges do
    throwError "the figure of the typing relations is out of date; the code says {actual}"

#check_typing_modes

end PiirakkaBook.Diagrams
