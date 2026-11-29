import PiirakkaBook.Examples
import PiirakkaBook.Formalization.Programs
import PiirakkaBook.Theorems.Computations
import PiirakkaBook.Theorems.SelfApplication
import Tartlet.Proofs.ContextTermination
import Tartlet.Proofs.ExecutableProgram

open Verso.Genre Manual InlineLean
open Verso.Code.External
open PiirakkaBook
open Tartlet.Semantics Tartlet.Implementation Tartlet.Proofs

set_option verso.exampleProject ".."
set_option verso.exampleModule "Tartlet.Proofs.Statements"

#doc (Manual) "Termination" =>
%%%
tag := "termination"
%%%

The {ref "soundness"}[previous section] ended with a table of three
outcomes. When `check` returns, there is a derivation. When it rejects,
there is none. The third row was a call without an outcome, and soundness
and completeness do not exclude it.

For someone who uses the interpreter, that row is the worst of the three.
It stands for an expression that you submit and to which you never get an
answer. In this section we look at the theorem that removes the row. The
theorem has assumptions, and we shall see with an example why it cannot
do without them.

# The statement

```anchor CheckerTermination
structure CheckerTermination : Prop where
  synthesis :
    ∀ {n} {context : SemanticContext n} (expression : Expr n),
    context.WellFormed →
    (synth context expression).Finishes
  checking :
    ∀ {n} {context : SemanticContext n} (expression : Expr n) {expected},
    context.WellFormed → ValidType context expected →
    (check context expression expected).Finishes
  typeFormation :
    ∀ {n} {context : SemanticContext n} (expression : Expr n),
    context.WellFormed →
    (formType context expression).Finishes
  familyFormation :
    ∀ {n} {context : SemanticContext n} (expression : Expr n) {domain},
    context.WellFormed → ValidType context domain →
    (formFamily context expression domain).Finishes
```

The structure has four parts, one for each function of the checker, like
`CheckerSound` in the previous section. The conclusion of each part is
`Finishes`. The {ref "computations"}[section on computations] defined it:
`computation.Finishes` holds when the computation has an outcome, which
is a value or a rejection. It does not hold when the outcome is `none`.

Take the second part, and read it line by line.

* The line with `∀` lists what the statement is about. The expression is
  in round brackets here. It is an explicit argument, which is written
  out when the theorem is used. Lean cannot find it from the rest,
  because no assumption mentions it.
* The next line has two assumptions. The context is well formed, and the
  value `expected` is a valid type in it.
* The last line is the conclusion. The function `check` finishes on this
  input.

Both assumptions come from the
{ref "well-formed-contexts"}[section on contexts].

* `context.WellFormed` says that the context was built from the empty
  context, entry by entry, and that every entry was checked in the
  entries before it.
* `ValidType context expected` says that the value `expected` is a type
  in the context. In the plainest case it is the value of an expression
  that forms a type.

:::table +header
*
  * Part
  * This finishes
  * if
*
  * `synthesis`
  * `synth context e`
  * the context is well formed
*
  * `checking`
  * `check context e A`
  * the context is well formed and `A` is a valid type
*
  * `typeFormation`
  * `formType context e`
  * the context is well formed
*
  * `familyFormation`
  * `formFamily context M A`
  * the context is well formed and `A` is a valid type
:::

Two of the functions take a value besides the context, and these are the
two that have a second assumption. No part has an assumption about the
expression.

The theorem `checkerTermination` proves the structure. Its proof is not a
tuple of four names, as it was for `checkerSound`. It is long, and the
last chapter gives an account of it.

# No assumption about the expression

Since nothing is assumed about the expression, the theorem covers the
expressions that have no type. For them the outcome is a rejection.

The section on computations used the term `omega` to show that the
evaluator does not always finish. It is the application of
`(lambda (x) (x x))` to itself. That was a `Term`, which is what the
checker produces. The checker takes an `Expr`, the syntax as the user
writes it. So we write the same text once more, as an expression.

```tartlet (error := "this expression needs a type annotation")
((lambda (x) (x x)) (lambda (x) (x x)))
```

```lean
def omegaSource : Expr 0 :=
  .app (.lam (.app (.var 0) (.var 0)))
    (.lam (.app (.var 0) (.var 0)))

example : (synth .empty omegaSource).Finishes :=
  checkerTermination.synthesis omegaSource .empty
```

The theorem is given two arguments, the expression and a proof that the
context is well formed. That proof is `.empty`, the constructor of
`SemanticContext.WellFormed` for the empty context.

The theorem says that there is an outcome, and it does not say which
one. For this expression the function is short enough to follow.

```lean
example :
    (synth .empty omegaSource).run
      = some (.error .cannotSynthesize) := by
  simp [synth, omegaSource]
```

The checker rejects the expression at its first `lambda`, which has no
annotation. Nothing has been evaluated at that point. The term on which
the evaluator would run forever is turned down before the evaluator gets
to see it.

# Where the checker evaluates

The checker calls the evaluator in many places. Rule App evaluates the
argument and applies the codomain of the function type to it. Rule Lam
opens the codomain with a fresh variable. Two types are compared by
reading both back, and read-back opens their closures. So the checker
finishes only if each of these evaluations does.

What is evaluated comes from two places.

* _Terms that the checker has made itself._ The argument of an
  application is evaluated after it has been checked against the domain.
  The checker evaluates a part of the expression only after it has
  accepted that part.
* _Values that the checker is handed._ The context and the expected type
  are inputs. They contain closures, and in the closures are terms that
  the checker has never looked at.

For the first kind, the checker's own work is the guarantee. For the
second kind there is none, and this is what the two assumptions are for.
The next two examples show a call of the checker without them.

# A type that is not valid

A `Value 0` can be written down by hand, and nothing makes it the value
of a type expression.

```lean
def loopingType : Value 0 :=
  .pi .nat (.syntax .empty (omegaIn 1))
```

`omegaIn m` is the term `omega` in a scope with `m` names. The term has
no free variables, so it is the same text in every scope. It is defined
in the sources of this book.

```lean
example : omegaIn 0 = omega := rfl
```

:::table +header
*
  * In Tartlet
  * In Lean
*
  * `(Pi ((n Nat)) ((lambda (x) (x x)) (lambda (x) (x x))))`
  * `loopingType`
*
  * `(lambda (n) zero)`
  * `.lam .zero`
:::

`loopingType` is a function type whose codomain is the self-application.
As a value it is a `pi` with the domain `Nat` and a closure, and the body
of the closure is that term. A closure keeps its body without evaluating
it, so the value itself is harmless.

Now we check `(lambda (n) zero)` against this type. The case of `check`
for a `lambda`, which the {ref "interpreter"}[section on the interpreter]
quoted, begins with the following line.

```
let type ← applyClosure codomain.weaken domain.freshNeutral
```

It opens the codomain with a fresh variable, to get the type that the
body is checked against. Opening the closure evaluates its body, and the
body is the self-application. That evaluation has no outcome, and so the
call of `check` has none.

```lean
theorem loopingType_check :
    (check .empty (.lam .zero) loopingType).run
      = none := by
  simp only [check, loopingType]
  exact noOutcome_bind _ (applyClosure_omegaIn _ _)
```

The first line of the proof unfolds `check` down to the line above. The
second line uses two lemmas.

* `applyClosure_omegaIn` says that opening a closure whose body is
  `omegaIn` has no outcome, for every environment and every argument.
* `noOutcome_bind` says that a `do` block has no outcome when its first
  step has none. This is the last row of the table for `addBoth` in the
  section on computations.

Both are proved in the sources of this book, in the file
`PiirakkaBook/Theorems/SelfApplication.lean`. The work is in the first
one. The section on computations followed the equations for `omega`
round in a circle and concluded that no outcome is ever reached. The
lemma proves that conclusion. Its proof is an induction over the way in
which Lean constructs `eval` as a least fixed point. With the lemma, the
claim about `omega` itself is a theorem.

```lean
example :
    (eval .empty omega : Computation (Value 0)).run
      = none :=
  omegaIn_noOutcome .empty
```

A call without an outcome does not finish.

```lean
theorem loopingType_unfinished :
    ¬ (check .empty (.lam .zero) loopingType).Finishes := by
  intro ⟨result, run⟩
  rw [loopingType_check] at run
  cases run
```

So the second part of `CheckerTermination` would be false without the
assumption `ValidType`. The empty context is well formed, the expression
is an ordinary one, and `check` still does not finish.

The theorem can also be read backwards. If `loopingType` were a valid
type, `check` would finish. It does not, and so the type is not valid.

```lean
example : ¬ ValidType .empty loopingType :=
  fun valid =>
    loopingType_unfinished
      (checkerTermination.checking
        (.lam .zero) .empty valid)
```

This fits the meaning of `ValidType`. A valid type is the value of an
expression that forms a type, and the interpreter does not accept the
expression that `loopingType` would be the value of.

```tartlet (error := "this expression needs a type annotation")
(Pi ((n Nat)) ((lambda (x) (x x)) (lambda (x) (x x))))
```

# A context that is not well formed

The same happens with a context. Take the context with one variable `f`
whose type is `loopingType`.

```lean
def loopingContext : SemanticContext 1 :=
  SemanticContext.empty.bind loopingType
```

In this context we synthesize a type for `(f zero)`, which is
`.app (.var 0) .zero` in Lean. The case of `synth` for an application
finds the type of `f`, checks `zero` against its domain `Nat`, and
evaluates `zero`. Its last step computes the type of the result.

```
applyClosure codomain value
```

It applies the codomain of the function type to the value of the
argument. The codomain is the closure with the self-application again.

```lean
theorem loopingContext_synth :
    (synth loopingContext (.app (.var 0) .zero)).run
      = none := by
  simp [synth, check, eval, loopingContext,
    loopingType, SemanticContext.bind,
    Environment.lookup, Value.weaken, Value.rename,
    Closure.rename]
  exact applyClosure_omegaIn _ _
```

Here `simp` follows the function through the steps that do finish, and
the lemma from above deals with the one that is left. By the first part
of the theorem, read backwards, the context is not well formed.

```lean
example : ¬ loopingContext.WellFormed := by
  intro wellFormed
  have ⟨result, run⟩ :=
    checkerTermination.synthesis
      (.app (.var 0) .zero) wellFormed
  rw [loopingContext_synth] at run
  cases run
```

The function `bind` adds a variable of any type to a context. The
relation `WellFormed` is stricter. Its constructor for a variable has the
premise that the type is a valid type, and `loopingType` is not one.

# Why a session meets the assumptions

For a call that is written by hand, as in the two examples, the
assumptions have to be established. For the interpreter they hold without
further work.

* A session starts with the empty context. Each definition is checked,
  and after that it is added to the context. The
  {ref "programs"}[section on programs] showed that a context stays well
  formed when a form is executed.
* The runner calls `synth` and `normalize`, which take a context and an
  expression and no expected type. `check` is called from inside the
  checker, with a type that the checker has computed itself.

A value like `loopingType` can therefore not get into a session. There
is no syntax for writing a value down. One can only write an expression,
and the expression above was rejected.

What remains for the proof is the first kind of evaluation, that of
terms which the checker has accepted. Such a term has a value, and the
value can be read back. This is a theorem in its own right. The
{ref "normalization"}[next section] states it, and the last chapter gives
an account of how it is proved.

# The checker decides typing

With termination, the third row of the table of the previous section
gets an answer.

:::table +header
*
  * Outcome of `check context e A`
  * Derivations of `Checks context e A t`
  * Why
*
  * it returns `t`
  * there is one, with this `t`
  * soundness
*
  * it rejects
  * there is none, for any `t`
  * completeness
*
  * it has no outcome
  * does not happen when the context is well formed and `A` is valid
  * termination
:::

The first two rows are all that is left, and each can be read in both
directions. The previous section showed that a rejection excludes a
derivation. Here is the converse: when there is no derivation, the
checker rejects.

```lean
example {context : SemanticContext n}
    {expected : Value n}
    (wellFormed : context.WellFormed)
    (valid : ValidType context expected)
    (expression : Expr n) :
    (∃ reason,
      (check context expression expected).run
        = some (.error reason)) ↔
      ¬ ∃ term,
        Checks context expression expected term :=
  check_rejects_iff
    (checkerTermination.checking
      expression wellFormed valid)
```

`check_rejects_iff` is a theorem about a call of `check` that finishes,
and termination provides that the call does.

So the question whether an expression has a given type is answered by
running a function. The function always answers, and its answer is right
in both directions. In the usual words, type checking for Tartlet is
decidable, and `check` is a procedure that decides it.

Two things are not said by this.

* There is no bound on the time. Types can contain computations of any
  length, and the checker runs them.
* The theorem is about the function `check` in the logic. That it has an
  outcome there means that the outcome is not `none`. The section on
  computations explained that `none` is how the logic speaks about a run
  that does not end. That the compiled program behaves like the function
  is something that we rely on Lean's compiler for.

# The normalizer and the runner

The function `normalize` produces what the interpreter prints. It
synthesizes a type for the expression, evaluates the term, and reads the
type and the value back. It finishes under the same assumption as
`synth`.

```lean
example {context : SemanticContext n}
    (wellFormed : context.WellFormed)
    (expression : Expr n) :
    (normalize context expression).Finishes :=
  normalizerFinishes wellFormed expression
```

Again the statement is for every expression. When the expression has no
type, the first step rejects, and that is the outcome. When it has one,
the three steps after it are an evaluation and two read-backs for a term
that the checker has accepted. That they finish is the theorem of the
next section.

The context `afterX` of the second chapter is the context of a session
that has defined `x` as `0`, and `afterX_wellFormed` is the proof that it
is well formed. Whatever is entered in that session, the normalizer
finishes on it.

```lean
example (expression : Expr 1) :
    (normalize afterX expression).Finishes :=
  normalizerFinishes afterX_wellFormed expression
```

The runner turns a computation without an outcome into the failure
`unfinished`. The section on the interpreter promised that this failure
does not occur for a program that starts in a well-formed state. That is
the third part of the structure `RunnerCorrect`, after the two parts
which the previous section showed.

```lean
example {initial : Program.State n}
    {program : Program n m} {error : ProgramError}
    (wellFormed : initial.WellFormed)
    (failed :
      runProgram initial program = .error error) :
    error.failure ≠ .unfinished :=
  runnerCorrect.finishes wellFormed failed
```

A `ProgramError` holds the number of the form that failed and the
failure. A state is well formed when its context is well formed and its
names are distinct, as the {ref "programs"}[section on programs] defined
it. The statement says: when the runner reports an error from such a
state, the failure is a duplicate definition or a rejection by the
checker, and never `unfinished`.

A session begins in the empty state, which is well formed. A program
that runs takes a well-formed state to a well-formed state. Both are
theorems, and together they give the state of the session of the second
chapter, in which `x` is defined.

```lean
example : Program.State.empty.WellFormed :=
  Program.State.emptyWellFormed

example : stateWithX.WellFormed :=
  session_runs.preservesWellFormed
    Program.State.emptyWellFormed
```

Every submission of a session thus starts in a well-formed state. A
rejected submission leaves the state as it was, and an accepted one
leaves the state that its program ran to. The failure `unfinished` is
part of the definition of the runner, and no session reaches it.

This completes the picture for the core of the interpreter. For whatever
is submitted, the runner comes back with the outputs or with an error,
and by the previous section it is the result that the rules of the second
chapter give. The next section looks at the output itself: what is known
about the normal form that is printed.
