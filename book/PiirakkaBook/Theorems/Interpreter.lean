import PiirakkaBook.Examples
import PiirakkaBook.Formalization.Programs
import Tartlet.Implementation.Program

open Verso.Genre Manual InlineLean
open Verso.Code.External
open PiirakkaBook
open Tartlet.Semantics Tartlet.Implementation

set_option verso.exampleProject ".."
set_option verso.exampleModule "Tartlet.Implementation.Check"

#doc (Manual) "The interpreter" =>
%%%
tag := "interpreter"
%%%

The interpreter has a function for each relation of the second chapter.
The {ref "computations"}[previous section] showed the evaluator. This
section lists all the functions and reads one from each of the other
groups against its rule: read-back, comparison, the checker, the
normalizer, and the runner for programs.

The point of the comparison is that the functions contain no ideas of
their own. Each one is its relation read as an instruction. The few
places where a function has to do more than the rule says are the
subject of the second part.

# The functions and their relations

:::table +header
*
  * Function
  * It is given
  * It returns
  * Relation
*
  * `eval`
  * an environment and a term
  * a value
  * `Evaluates`
*
  * `applyValue`
  * two values
  * a value
  * `Applies`
*
  * `readType`
  * a type value
  * a term
  * `ReadsType`
*
  * `readTerm`
  * a type value and a value
  * a term
  * `ReadsTerm`
*
  * `readNeutral`
  * a blocked computation
  * a term
  * `ReadsNeutral`
*
  * `compareTypes`
  * two type values
  * nothing
  * `TypesAgree`
*
  * `compareValues`
  * a type value and two values
  * nothing
  * `ValuesAgree`
*
  * `synth`
  * a context and an expression
  * a term and a type
  * `Synthesizes`
*
  * `check`
  * a context, an expression, and a type
  * a term
  * `Checks`
*
  * `formType`
  * a context and an expression
  * a term, a type value, and a level
  * `FormsType`
*
  * `formFamily`
  * a context, an expression, and a domain
  * a term, a value, and a level
  * `FormsFamily`
*
  * `normalize`
  * a context and an expression
  * a term
  * `NormalizesExpr`
*
  * `runProgram`
  * a state and a program
  * a state and a list of outputs
  * `Program.Runs`
:::

The eliminators other than application have functions of their own as
well: `projectFirst`, `projectSecond`, `inductNat`, and `transport`.

The columns "given" and "returns" are the columns "given" and "found" of
the {ref "typing"}[section on typing]. There they were a way of reading a
relation. Here they are the arguments and the result of a function. All
functions but the last return a `Computation`, so each can return,
reject, or have no outcome. The two comparison functions return nothing
when they succeed. For them the outcome is the whole answer: they return
when the two things agree, and they reject when they do not.

# What a function adds to its relation

A relation says when something holds. A function has to produce an
answer, and this asks for three things that a relation does not need.

* A function has a case for every input. Where the relation has no rule,
  the function rejects.
* A function tries its cases in a fixed order. A relation has no order
  among its rules.
* A function computes what a rule only names. Where a premise of a rule
  mentions a type of a certain form, the function computes the type
  first and then looks at its form.

Each of the three comes up in the examples below.

# Read-back at a function type

The function `readTerm` takes a type and a value and looks at both. This
is its case for a function type.

```anchor readTerm.pi (module := Tartlet.Implementation.ReadBack)
    | .pi domain codomain, function =>
      let fresh := domain.freshNeutral
      let resultType ← applyClosure codomain.weaken fresh
      let result ← applyValue function.weaken fresh
      return .lam (← readTerm resultType result)
```

The pattern asks for a type of the form `.pi domain codomain` and puts no
condition on the value, which gets the name `function`. The four lines
are the constructor `lam` of `ReadsTerm` from the
{ref "read-back"}[section on read-back].

:::table +header
*
  * In the function
  * Premise of `ReadsTerm.lam`
*
  * `let fresh := domain.freshNeutral`
  * the fresh variable that the two premises below share
*
  * `applyClosure codomain.weaken fresh`
  * `codomainAtFresh`
*
  * `applyValue function.weaken fresh`
  * `functionAtFresh`
*
  * `readTerm resultType result`
  * `bodyRead`
:::

`applyClosure` applies a closure to a value. It is `applyValue` for the
function value that is built from the closure.

The function has the cases of the table "The type decides" of that
section, in an order. A value is read at `Trivial` before its form is
looked at. A neutral value is read by `readNeutral` at the four kinds of
type that the definition `PlainNeutralType` listed. The last case of the
function catches every other pair of a type and a value, and rejects.

# Comparing

```anchor compareTypes (module := Tartlet.Implementation.Conversion)
def compareTypes (left right : Value n) : Computation Unit := do
  let left ← readType left
  let right ← readType right
  unless compareNormal left right do
    throw .conversion
```

The definition `TypesAgree left right` said that there are two terms that
are normal forms of the two types and are equal as normal forms. The
function finds the two terms by reading the types back, and it compares
them. If the comparison fails, it rejects with `conversion`. The names
`left` and `right` are used twice. After the first two lines they stand
for the terms and no longer for the values.

```anchor compareNormal (module := Tartlet.Implementation.Conversion)
def compareNormal (left right : Term n) : Bool :=
  compareForms left.eraseLevels right.eraseLevels
```

`compareNormal` is the counterpart of `NormalEq`. There is a difference
in kind between the two. `NormalEq left right` is a proposition. It can
be proved or refuted, but it is not something that a program can test.
`compareNormal left right` is a `Bool`, a value that the program
computes. It erases the levels, like `NormalEq`, and then goes through
the two expressions form by form.

```lean
example :
    compareNormal (n := 2)
      (.the .absurd (.var 0)) (.the .absurd (.var 1))
      = true :=
  rfl

example :
    compareNormal (n := 2) (.var 0) (.var 1) = false :=
  rfl
```

These are the two examples that the section on read-back gave for
`NormalEq`: two elements of `Absurd` are equal, and two different
variables are not.

```lean
example :
    (compareTypes (n := 0) .nat .nat).Returns () := by
  simp [compareTypes, readType, compareNormal, compareForms,
    Syntax.eraseLevels, Computation.Returns]

example :
    (compareTypes (n := 0) .nat .atom).run
      = some (.error .conversion) := by
  simp [compareTypes, readType, compareNormal, compareForms,
    Syntax.eraseLevels]
```

The value `()` is the one value of the type `Unit`.

# The checker

The four functions of the checker are defined together, like the four
relations. Synthesis returns two things, and they are put into a
structure.

```anchor SynthResult
structure SynthResult (n : Nat) where
  term : Term n
  type : Value n
```

The case of `synth` for an application is rule App.

```anchor synth.app
    | .app function argument =>
      let function ← synth context function
      match function.type with
      | .pi domain codomain =>
        let argument ← check context argument domain
        let value ← eval context.values argument
        return ⟨.app function.term argument, ← applyClosure codomain value⟩
      | _ => throw .unexpectedShape
```

:::table +header
*
  * In the function
  * Premise of `Synthesizes.app`
*
  * `synth context function`, and the `match` on its type
  * `functionSynth`
*
  * `check context argument domain`
  * `argumentChecks`
*
  * `eval context.values argument`
  * `argumentEval`
*
  * `applyClosure codomain value`
  * `codomainAtArgument`
:::

The first row shows a function computing what a rule names. The premise
`functionSynth` asks that the function synthesizes a type of the form
`.pi domain codomain`. The code cannot ask for a form in advance. It
synthesizes the type, whatever it is, and then looks at it with `match`.
A function type gives `domain` and `codomain` for the rest of the case.
Any other type is rejected.

The code reuses names here as well. After the first line `function` is
the result of synthesis, with a term and a type. After the line with
`check`, `argument` is the term of the argument, which is what
evaluation needs.

`check` looks at the expression first.

```anchor check.lam
  def check (context : SemanticContext n) (expression : Expr n)
      (expected : Value n) : Computation (Term n) := do
    match expression with
    | .lam body =>
      match expected with
      | .pi domain codomain =>
        let type ← applyClosure codomain.weaken domain.freshNeutral
        return .lam (← check (context.bind domain) body type)
      | _ => throw .unexpectedShape
```

This is rule Lam. A `lambda` is checked against a function type. The
type of the body is the codomain at a fresh variable, and the body is
checked in the context that `bind` extends. Against a type of another
form a `lambda` is rejected.

There are cases of this kind for the seven forms that have a checking
rule. The last case of `check` takes every other expression.

```anchor check.conv
    | expression =>
      let actual ← synth context expression
      compareTypes actual.type expected
      return actual.term
  partial_fixpoint
```

This is rule Conv. The type is synthesized and compared with the
expected one. The first chapter called this rule a fallback, used when
no checking rule for the form applies. The relation `Checks` did not
need the word, because a relation has no order among its rules. In the
function the order is back, and Conv is the last case.

Here is `check` on `(lambda (y) y)` against the type
`(Pi ((y Nat)) Nat)`, in the empty context.

1. The expression is a `lambda` and the type is a function type. The
   domain is `Nat`.
2. `applyClosure` opens the codomain with a fresh variable and returns
   `Nat`, the type of the body.
3. `check` is called on the body `y`, with the type `Nat`, in the context
   with the one entry `y : Nat`.
4. A variable has no checking rule, so this is the last case. `synth`
   returns the variable as a term, and its type `Nat` from the context.
5. `compareTypes` compares `Nat` with `Nat` and returns.
6. The term of the body is the variable, and the result of the whole is
   a `lambda` around it.

These are the steps of the derivation that the section on typing built
for the same expression, with `Checks.lam` at the bottom and `Checks.conv`
above it.

Where a relation has no derivation, the function rejects. The
{ref "relations"}[first section] of the second chapter proved that `zero`
does not check against `Atom`, and that it synthesizes no type.

```lean
example : (check .empty .zero .nat).Returns .zero := by
  simp [check, Computation.Returns]

example (context : SemanticContext n) :
    (check context .zero .atom).run
      = some (.error .unexpectedShape) := by
  simp [check]

example :
    (synth .empty (.zero : Expr 0)).run
      = some (.error .cannotSynthesize) := by
  simp [synth]
```

# The normalizer

```anchor normalize
def normalize (context : SemanticContext n) (expression : Expr n) :
    Computation (Term n) := do
  let synthesized ← synth context expression
  let value ← eval context.values synthesized.term
  return .the (← readType synthesized.type)
    (← readTerm synthesized.type value)
```

`normalize` computes what the interpreter prints for an expression. Its
four computations are the four premises of the one constructor of
`NormalizesExpr`: synthesis, evaluation, read-back of the type, and
read-back of the value at the type. The result is the normal form with
its type as an annotation.

This function is not recursive, and it needs no `partial_fixpoint`. It
can still have no outcome, because the functions that it calls can.

# The runner

The functions so far are the core of the interpreter. Around them is
the function that runs a program. It does not return a `Computation`.
A core computation that has no outcome is turned into a failure here.

```anchor ProgramFailure (module := Tartlet.Implementation.Program)
inductive ProgramFailure where
  | duplicateDefinition (name : String)
  | rejected (reason : Rejection)
  | unfinished
  deriving Repr, DecidableEq
```

```anchor finish (module := Tartlet.Implementation.Program)
def finish (computation : Computation α) : Except ProgramFailure α :=
  match computation.run with
  | some (.ok value) => .ok value
  | some (.error reason) => .error (.rejected reason)
  | none => .error .unfinished
```

`finish` takes the three outcomes of a computation to the two of an
`Except`. A value stays a value. A rejection becomes the failure
`rejected`, and no outcome becomes the failure `unfinished`.

The last line belongs to the logic, like `none` itself. A running
program never gets to it, because a computation without an outcome does
not come back. The line is there so that the function is defined for
every computation. The section on termination shows that this failure
does not occur for a program that starts in a well-formed state.

```anchor executeForm (module := Tartlet.Implementation.Program)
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
```

`executeForm` is the relation `Form.Executes` of the
{ref "programs"}[section on programs], and it has the two cases of that
relation.

:::table +header
*
  * In the function
  * In `Form.Executes`
*
  * `normalize state.context expression`
  * the premise of the constructor `expression`
*
  * the test with `any`
  * the premise `fresh` of the constructor `define`
*
  * `synth state.context body`
  * the premise `synthesis`
*
  * `eval state.context.values result.term`
  * the premise `evaluation`
:::

The premise `fresh` said that the new name differs from every name of
the state. That is a proposition about all indices. The function tests
it by going through the list of the indices, which `List.finRange`
produces, and it fails with `duplicateDefinition` when it finds the name.

`runProgram` executes the forms of a program one after the other with
`executeForm`. It hands each form the state that the form before it
left, and it collects the outputs. If a form fails, the function stops
and returns an error with the number of that form. Its result is either
an error, or the final state together with all outputs. No state from
the middle of a failed program gets out, which is the rule that a
submission is accepted or rejected as a whole.

The session of the section on programs, and the submission that defined
`x` twice, show the two results.

```tartlet (output := "0")
(define x 0)
x
```

```tartlet (error := "'x' is already defined")
(define x 0)
(define x 0)
```

Around the runner is the frontend. It reads the text of a submission,
turns names into indices, calls `runProgram`, and prints the outputs or
the message for the failure. The theorems of this chapter are not about
the frontend. It is tested, and not proved.
