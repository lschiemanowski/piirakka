import PiirakkaBook.Examples
import PiirakkaBook.Formalization.Contexts
import Tartlet.Semantics.Program

open Verso.Genre Manual InlineLean
open Verso.Code.External
open PiirakkaBook
open Tartlet.Semantics

set_option verso.exampleProject ".."
set_option verso.exampleModule "Tartlet.Semantics.Program"

#doc (Manual) "Programs" =>
%%%
tag := "programs"
%%%

The {ref "first-session"}[first session] described what the interpreter
does with a submission. A submission is a sequence of forms. A definition
adds a name, and an expression prints its normal form with its type. The
submission is accepted or rejected as a whole.

This section gives that description as definitions. They are the top
layer of the semantics, and they use the relations of the earlier
sections without adding to them. One small session is followed through
all the layers.

```tartlet (output := "0")
(define x 0)
x
```

# What an expression prints

```anchor NormalizesExpr
inductive NormalizesExpr : {n : Nat} →
    SemanticContext n → Expr n → Term n → Prop where
```

```anchor NormalizesExpr.annotated
  | annotated
      (synthesis : Synthesizes context expression term type)
      (evaluation : Evaluates context.values term value)
      (typeRead : ReadsType type typeTerm)
      (valueRead : ReadsTerm type value valueTerm) :
      NormalizesExpr context expression (.the typeTerm valueTerm)
```

`NormalizesExpr context expression normal` says that the expression has
the normal form `normal` in the context. The relation has one
constructor, and its four premises are the four stages that an expression
goes through. Each stage is a relation of an earlier section.

:::table +header
*
  * Premise
  * What it does
  * Section
*
  * `synthesis`
  * finds the term and the type of the expression
  * {ref "typing"}[Typing]
*
  * `evaluation`
  * evaluates the term in the values of the context
  * {ref "evaluation"}[Evaluation]
*
  * `typeRead`
  * reads the type back
  * {ref "read-back"}[Read-back]
*
  * `valueRead`
  * reads the value back at the type
  * {ref "read-back"}[Read-back]
:::

The result is `.the typeTerm valueTerm`, the normal form of the value
annotated with the normal form of the type. The first chapter wrote it
as $`(R(A, \lbrack\!\lbrack t \rbrack\!\rbrack) : Q(A))`.

The second form of the session is the expression `x`. It is checked in
the context `afterX` of the {ref "typing"}[section on typing], which has
the entry $`x : \mathsf{Nat} := \mathsf{zero}`.

:::table +header
*
  * In Tartlet
  * In Lean
*
  * the expression `x`
  * `.var 0`
*
  * what is printed, `0`
  * `.the .nat .zero`
:::

```lean
theorem x_normalizes :
    NormalizesExpr afterX (.var 0) (.the .nat .zero) :=
  NormalizesExpr.annotated
    (synthesis := Synthesizes.var 0)
    (evaluation := Evaluates.var 0)
    (typeRead := ReadsType.nat)
    (valueRead := ReadsTerm.zero)
```

Rule Var finds the type `Nat` in the context. Evaluation finds the value
`zero` there. The type is read back as `Nat` and the value as `zero`. The
normal form is `(the Nat zero)`, and the printer writes a number with
this annotation as the numeral alone.

The picture at the {ref "formalization"}[start of this chapter] followed
the expression `(identity zero)` through the same four stages. With the
derivations of the earlier sections, its normal form is the following.

```lean
example :
    NormalizesExpr identityDefined
      (.app (.var 0) .zero) (.the .nat .zero) :=
  NormalizesExpr.annotated
    (synthesis :=
      Synthesizes.app (Synthesizes.var 0) Checks.zero
        Evaluates.zero (Applies.beta Evaluates.nat))
    (evaluation :=
      Evaluates.app (Evaluates.var 0) Evaluates.zero
        (Applies.beta (Evaluates.var 0)))
    (typeRead := ReadsType.nat)
    (valueRead := ReadsTerm.zero)
```

# Forms and programs

```anchor Form
inductive Form : Nat → Nat → Type where
```

```anchor Form.expression
  | expression (expression : Expr n) : Form n n
```

```anchor Form.define
  | define (name : String) (body : Expr n) : Form n (n + 1)
```

A form is an expression or a definition. The type `Form n m` has two
numbers. The first is the number of names in scope before the form, and
the second the number after it. An expression leaves the scope as it is.
A definition adds one name, so it is a `Form n (n + 1)`. Its body is an
`Expr n` and cannot mention the name that is being defined.

The constructor `define` stores the name as a string. Inside expressions
the name has become an index, but the session has to remember it, to
reject a second definition of the same name.

```anchor Program
inductive Program : Nat → Nat → Type where
```

```anchor Program.nil
  | nil : Program n n
```

```anchor Program.cons
  | cons (form : Form n m) (rest : Program m k) : Program n k
```

A program is a list of forms. The scope in which a form ends is the scope
in which the rest begins, which is what the shared `m` in `cons` says. A
`Program n k` starts with `n` names and ends with `k`.

:::table +header
*
  * In Tartlet
  * In Lean
  * Type
*
  * `(define x 0)`
  * `.define "x" (.the .nat .zero)`
  * `Form 0 1`
*
  * `x`
  * `.expression (.var 0)`
  * `Form 1 1`
*
  * both forms
  * `.cons defineX (.cons printX .nil)`
  * `Program 0 1`
:::

```lean
def defineX : Form 0 1 := .define "x" (.the .nat .zero)

def printX : Form 1 1 := .expression (.var 0)

def sessionProgram : Program 0 1 :=
  .cons defineX (.cons printX .nil)
```

The body of the definition is `.the .nat .zero`, because the reader
expands the numeral `0` to `(the Nat zero)`. The frontend of the
interpreter produces such a program from the text of a submission.

# The state of a session

```anchor State
structure State (n : Nat) where
  names : Fin n → String
  context : SemanticContext n
```

Between two submissions the interpreter keeps a state. It has the names
of the definitions so far, one for each index, and the context with their
types and values. The state of a new session is `State.empty`, with no
name and the empty context.

```anchor State.define
def State.define (state : State n) (name : String)
    (type value : Value n) : State (n + 1) where
  names := Fin.cases name state.names
  context := state.context.define type value
```

`state.define name type value` is the state after a definition. The new
name gets index `0`, and the names before it move up by one. The context
grows by `SemanticContext.define`, which the
{ref "semantic-context"}[section on typing] introduced.

After `(define x 0)` the state is the following.

```lean
def stateWithX : Program.State 1 :=
  Program.State.empty.define "x" .nat .zero

example : stateWithX.names 0 = "x" := rfl

example : stateWithX.context = afterX := rfl
```

A state can be well formed, as a context can.

```anchor State.WellFormed
def State.WellFormed (state : State n) : Prop :=
  state.context.WellFormed ∧ Function.Injective state.names
```

Its context has to be {ref "well-formed-contexts"}[well formed], and its
names have to be distinct. `Function.Injective` says that two different
indices have two different names.

# Executing a form

```anchor Form.Executes
inductive Form.Executes : {n m : Nat} →
    Form n m → Program.State n → Program.State m →
    Option Program.Output → Prop where
```

`Form.Executes form before after result` says what one form does. It
takes the state `before` to the state `after`. The `result` is what the
form prints, and it is optional, because a definition prints nothing.

```anchor Form.Executes.expression
  | expression (normalization : NormalizesExpr state.context expr normal) :
      Executes (.expression expr) state state (some ⟨_, state.names, normal⟩)
```

An expression is normalized in the context of the state. The state stays
the same: `state` stands in the conclusion both as the state before and
as the state after. The result is `some` output. An output consists of
the size of the scope, the names of the scope, and the normal form. The
underscore is the size, which Lean fills in.

```anchor Form.Executes.define
  | define
      (fresh : ∀ slot : Fin n, name ≠ state.names slot)
      (synthesis : Synthesizes state.context body term type)
      (evaluation : Evaluates state.context.values term value) :
      Executes (.define name body) state (state.define name type value) none
```

A definition has three premises.

* `fresh` says that the name differs from every name of the state.
* `synthesis` finds the type of the body.
* `evaluation` finds its value.

The state after it is `state.define name type value`, and the result is
`none`. This is the first chapter's account of `(define x t)`: the
interpreter determines the type of `t`, evaluates it, and adds an entry
with that type and value.

For the session, the first form goes from the empty state to
`stateWithX`.

```lean
theorem defineX_executes :
    Form.Executes defineX .empty stateWithX none :=
  Form.Executes.define
    (fresh := fun slot => slot.elim0)
    (synthesis :=
      Synthesizes.ann
        (FormsType.type Synthesizes.nat Evaluates.nat)
        Checks.zero)
    (evaluation := Evaluates.the .nat Evaluates.zero)
```

The empty state has no name, so the premise `fresh` is about the indices
below `0`. There are none, and `slot.elim0` settles it. The other two
premises are the derivations for `(the Nat zero)` that were used for the
context `afterX`.

The second form prints its result and keeps the state.

```lean
def outputX : Program.Output :=
  ⟨1, stateWithX.names, .the .nat .zero⟩

theorem printX_executes :
    Form.Executes printX
      stateWithX stateWithX (some outputX) :=
  Form.Executes.expression x_normalizes
```

The premises `synthesis` and `evaluation` of a definition are the
premises of the constructor `define` of
{ref "well-formed-contexts"}[well-formed contexts]. So a definition takes
a well-formed context to a well-formed context, as the previous section
announced.

```lean
example {state : Program.State n}
    {next : Program.State (n + 1)}
    {x : String} {body : Expr n}
    (wellFormed : state.context.WellFormed)
    (execution :
      Form.Executes (.define x body) state next none) :
    next.context.WellFormed := by
  cases execution with
  | define fresh synthesis evaluation =>
    exact .define wellFormed synthesis evaluation
```

# Running a program

```anchor Program.Runs
inductive Program.Runs :
    {n m : Nat} → Program n m → State n → State m → List Output → Prop where
```

```anchor Program.Runs.nil
  | nil : Runs .nil state state []
```

```anchor Program.Runs.cons
  | cons
      (first : Form.Executes form initial next result)
      (rest : Runs remaining next final results) :
      Runs (.cons form remaining) initial final (result.toList ++ results)
```

`Program.Runs program initial final results` says that the program takes
the state `initial` to the state `final` and prints the list `results`.
The empty program changes nothing and prints nothing. For a program with
a first form, that form is executed, and the rest runs from the state
`next` that it leaves.

The results are collected in order. `result.toList` turns the optional
result of the first form into a list with one element or none, and `++`
puts it in front of the results of the rest.

The session runs from the empty state to `stateWithX` and prints one
result.

```lean
theorem session_runs :
    Program.Runs sessionProgram
      .empty stateWithX [outputX] :=
  Program.Runs.cons defineX_executes
    (Program.Runs.cons printX_executes Program.Runs.nil)
```

The derivation has the shape of the program: one `cons` for each form,
and `nil` at the end.

# Submissions

A submission is what the user hands to the interpreter. The frontend
either turns it into a program or fails.

```anchor Submission
inductive Submission (n : Nat) where
```

```anchor Submission.invalidSource
  | invalidSource
```

```anchor Submission.forms
  | forms (program : Program n m)
```

`invalidSource` is a submission that could not be read, for example
because a parenthesis is missing or a name is not known. `forms` is one
that was read as a program.

```anchor Completes
inductive Completes : {n m : Nat} →
    Submission n → Program.State n → Program.State m →
    List Program.Output → Status → Prop where
```

`Completes submission initial final results status` relates a submission
and the state before it to the state after it, to what is printed, and to
a status. The status is `committed` or `rejected`. The relation is in the
namespace `Submission`.

```anchor Completes.commit
  | commit (run : Program.Runs program initial final results) :
      Completes (.forms program) initial final results .committed
```

```anchor Completes.rejectSource
  | rejectSource : Completes .invalidSource initial initial [] .rejected
```

```anchor Completes.rejectBatch
  | rejectBatch
      (failed :
        ¬ ∃ final results, Program.Runs program initial final results) :
      Completes (.forms program) initial initial [] .rejected
```

:::table +header
*
  * Constructor
  * When
  * State afterwards
  * Printed
*
  * `commit`
  * the program runs
  * the final state of the run
  * all results of the run
*
  * `rejectSource`
  * the submission cannot be read
  * the state before
  * nothing
*
  * `rejectBatch`
  * the program has no run
  * the state before
  * nothing
:::

The two rejecting constructors have `initial` in both places for the
state, and the empty list for the results. This is the rule that a
submission is accepted or rejected as a whole. When the third form of a
submission fails, the definitions of the first two forms are not kept and
their results are not printed.

The premise of `rejectBatch` reads: there are no `final` and `results`
such that the program runs from `initial` to `final` with these results.
It does not say which form fails or why.

The session of this section is committed.

```lean
example :
    Submission.Completes (.forms sessionProgram)
      .empty stateWithX [outputX] .committed :=
  Submission.Completes.commit session_runs
```

The following submission is rejected, because it defines `x` twice.

```tartlet (error := "'x' is already defined")
(define x 0)
(define x 0)
```

To reject it in Lean, one has to show that it has no run. A run would
execute both forms. The second execution would need the premise `fresh`,
which says that the name `"x"` differs from the name at index `0`. That
name is `"x"`.

```lean
def definedTwice : Program 0 2 :=
  .cons defineX
    (.cons (.define "x" (.the .nat .zero)) .nil)

theorem definedTwice_fails :
    ¬ ∃ final results,
      Program.Runs definedTwice .empty final results := by
  intro ⟨_, _, run⟩
  cases run with
  | cons first rest =>
    cases first
    cases rest with
    | cons second _ =>
      cases second with
      | define fresh _ _ => exact fresh 0 rfl

example :
    Submission.Completes (.forms definedTwice)
      .empty .empty [] .rejected :=
  Submission.Completes.rejectBatch definedTwice_fails
```

The proof takes a supposed run apart with `cases`, form by form, until it
reaches the premise `fresh` of the second definition. The state after the
rejected submission is the empty state, although the first form on its
own would have been accepted.

# The end of the specification

`Submission.Completes` is the outermost relation of the semantics. What
the interpreter is supposed to do with a submission is stated by it, and
everything below it has been covered in this chapter.

* A submission completes when its program runs, or when it has no run.
* A program runs when each form executes.
* A form executes by synthesis and evaluation, and an expression is read
  back in addition.
* Synthesis uses the four typing relations, which evaluate, open
  closures, and compare by read-back.

None of this can be run. `rejectBatch` shows it most clearly. Its premise
is the absence of a derivation, and nothing in the definition says how
to find out that no derivation exists. A program whose evaluation would
never end has no run either, so by this definition it is rejected, while
an interpreter that simply computed would not come back with an answer.

The next chapter introduces the functions that do compute: an evaluator,
a function for read-back, a checker, and an interpreter for submissions.
It then states the theorems that connect them to the relations of this
chapter. Among them is the theorem that the checker always comes to an
end.
