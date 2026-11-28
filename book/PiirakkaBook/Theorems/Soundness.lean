import PiirakkaBook.Examples
import PiirakkaBook.Formalization.Programs
import Tartlet.Proofs.Correctness
import Tartlet.Proofs.ExecutableProgram

open Verso.Genre Manual InlineLean
open Verso.Code.External
open PiirakkaBook
open Tartlet.Semantics Tartlet.Implementation Tartlet.Proofs

set_option verso.exampleProject ".."
set_option verso.exampleModule "Tartlet.Proofs.Statements"

#doc (Manual) "Soundness and completeness" =>
%%%
tag := "soundness"
%%%

The {ref "interpreter"}[previous section] read the functions of the
interpreter against the relations and found the same steps in both. That
was a comparison by eye. The two theorems of this section make it exact.

* _Soundness_: when a function returns a result, the relation holds for
  that result.
* _Completeness_: when the relation holds for a result, the function
  returns that result.

We look at the statements for the checker first, then at what they say
about a particular expression, and then at the same theorems for the
other functions.

# Soundness of the checker

```anchor CheckerSound
structure CheckerSound : Prop where
  synthesis :
    ∀ {n} {context : SemanticContext n} {expression term type},
    (synth context expression).Returns ⟨term, type⟩ →
    Synthesizes context expression term type
  checking :
    ∀ {n} {context : SemanticContext n} {expression expected term},
    (check context expression expected).Returns term →
    Checks context expression expected term
  typeFormation :
    ∀ {n} {context : SemanticContext n} {expression term type level},
    (formType context expression).Returns ⟨term, type, level⟩ →
    FormsType context expression term type level
  familyFormation :
    ∀ {n} {context : SemanticContext n}
      {expression domain term motive level},
    (formFamily context expression domain).Returns ⟨term, motive, level⟩ →
    FormsFamily context expression domain term motive level
```

This is a `structure` whose type is `Prop`. It is a proposition that
consists of four statements, and each has a name. The structure only
states them. The proof is a theorem whose type is the structure.

```anchor checkerSound (module := Tartlet.Proofs.Correctness)
theorem checkerSound : CheckerSound :=
  ⟨synth_sound, check_sound, formType_sound, formFamily_sound⟩
```

The first line says that `checkerSound` is a proof of `CheckerSound`. The
second line is the proof. The angle brackets build the structure from
its four parts, in the order in which the structure lists them. Each of
the four names is a theorem of its own and proves one part: `synth_sound`
proves `synthesis`, `check_sound` proves `checking`, and so on. This is
all there is to `checkerSound`. The work is in those four theorems, and
the last chapter gives an account of it.

A part is taken out of the theorem with a dot. `checkerSound.checking`
is the proof of the second part, the one that `check_sound` provided.

The four parts have the same form, one for each function of the checker.
Take the second.

* The line with `∀` lists what the statement is about: a scope, a
  context, an expression, an expected type, and a term. The braces say
  that Lean finds them from the rest.
* The line before the arrow is the assumption. The function `check`,
  given the context, the expression, and the type, returns the term.
* The line after the arrow is the conclusion. The relation `Checks`
  holds for the same four things.

In words: whatever `check` returns has a derivation.

:::table +header
*
  * Part
  * If this returns
  * then this holds
*
  * `synthesis`
  * `synth context e`, with `t` and `A`
  * `Synthesizes context e t A`
*
  * `checking`
  * `check context e A`, with `t`
  * `Checks context e A t`
*
  * `typeFormation`
  * `formType context e`, with `t`, `A`, and `i`
  * `FormsType context e t A i`
*
  * `familyFormation`
  * `formFamily context M A`, with `t`, `F`, and `i`
  * `FormsFamily context M A t F i`
:::

The statement has no condition on the context or on the expected type.
It holds for every input, sensible or not. Soundness does not say that
the result is meaningful. It says that the function and the relation
agree, and the meaning is the business of the relation.

# Completeness of the checker

```anchor CheckerComplete
structure CheckerComplete : Prop where
  synthesis :
    ∀ {n} {context : SemanticContext n} {expression term type},
    Synthesizes context expression term type →
    (synth context expression).Returns ⟨term, type⟩
  checking :
    ∀ {n} {context : SemanticContext n} {expression expected term},
    Checks context expression expected term →
    (check context expression expected).Returns term
  typeFormation :
    ∀ {n} {context : SemanticContext n} {expression term type level},
    FormsType context expression term type level →
    (formType context expression).Returns ⟨term, type, level⟩
  familyFormation :
    ∀ {n} {context : SemanticContext n}
      {expression domain term motive level},
    FormsFamily context expression domain term motive level →
    (formFamily context expression domain).Returns ⟨term, motive, level⟩
```

Each part is the corresponding part of `CheckerSound` with the two lines
around the arrow exchanged. The assumption is now a derivation, and the
conclusion is that the function returns. In words: whatever has a
derivation is returned by `check`.

The conclusion says `Returns`. So completeness says two things about a
function. It finishes on this input, and the result is the one of the
derivation.

The theorem that proves the structure is built like `checkerSound`, from
one theorem for each function of the checker.

```anchor checkerComplete (module := Tartlet.Proofs.Correctness)
theorem checkerComplete : CheckerComplete :=
  ⟨synth_complete, check_complete, formType_complete, formFamily_complete⟩
```

The two theorems together say that returning and having a derivation
are the same.

```lean
example {context : SemanticContext n}
    {expression : Expr n} {expected : Value n}
    {term : Term n} :
    (check context expression expected).Returns term ↔
      Checks context expression expected term :=
  ⟨checkerSound.checking, checkerComplete.checking⟩
```

# From a derivation to a result

Completeness turns every derivation of the second chapter into a fact
about the interpreter. The {ref "typing"}[section on typing] built a
derivation for `(lambda (y) y)` against the type `(Pi ((y Nat)) Nat)` and
gave it the name `identityChecks`.

:::table +header
*
  * In Tartlet
  * In Lean
*
  * the expression `(lambda (y) y)`
  * `.lam (.var 0)`
*
  * the type `(Pi ((y Nat)) Nat)`
  * `natFunction`
*
  * the derivation
  * `identityChecks`, a proof of `Checks .empty (.lam (.var 0)) natFunction (.lam (.var 0))`
:::

Applied to that derivation, completeness says what the function does.

```lean
example :
    (check .empty (.lam (.var 0)) natFunction).Returns
      (.lam (.var 0)) :=
  checkerComplete.checking identityChecks
```

Nothing was computed in this proof. The previous section followed the
six steps of `check` on this expression by hand. The theorem gives the
result without the steps: the derivation exists, so the function returns
it.

The same holds in a context that makes no sense. The section on
well-formed contexts wrote down the context `nonsense`, in which a
variable has the type `zero`, and noted that rule Var derives a type for
that variable all the same. The function does what the rule says.

```lean
example :
    (synth nonsense (.var 0)).Returns ⟨.var 0, .zero⟩ :=
  checkerComplete.synthesis (Synthesizes.var 0)
```

# What a rejection means

Soundness and completeness speak about a function that returns. The
other two outcomes follow from them.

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
  * there is none, for any `t`
  * completeness
:::

The second row is a theorem of its own. If there were a derivation,
completeness would make the function return, and a function that has
rejected has not returned.

```lean
example {context : SemanticContext n}
    {expression : Expr n} {expected : Value n}
    {term : Term n} {reason : Rejection}
    (rejected :
      (check context expression expected).run
        = some (.error reason)) :
    ¬ Checks context expression expected term :=
  check_rejection rejected
```

The first section of the second chapter proved by hand that `zero` does
not check against `Atom`, by going through the rules. The previous
section showed that `check` rejects this input. With the theorem, the
second fact gives the first.

```lean
example (term : Term 0) :
    ¬ Checks .empty .zero .atom term :=
  check_rejection (reason := .unexpectedShape)
    (by simp [check])
```

So a rejection by the checker is as reliable as an acceptance. An
expression that the interpreter turns down has no type by the rules.

There is a second consequence. A function has one result. Two
derivations for the same expression and type therefore end in the same
term.

```lean
example {context : SemanticContext n}
    {expression : Expr n} {expected : Value n}
    {first second : Term n}
    (one : Checks context expression expected first)
    (other : Checks context expression expected second) :
    first = second := by
  have returned := checkerComplete.checking one
  rw [Computation.Returns,
    checkerComplete.checking other] at returned
  cases returned
  rfl
```

The proof takes both derivations to a result of `check` and compares the
results. The same argument shows that an expression synthesizes at most
one type.

The third row of the table is the gap that these two theorems leave.
They do not exclude that the function has no outcome. The
{ref "termination"}[next section] does.

# The other functions

Every function of the interpreter has the same two theorems. Stated
together, each pair is an equivalence.

```lean
example {env : Environment n m} {term : Term m}
    {value : Value n} :
    (eval env term).Returns value ↔
      Evaluates env term value :=
  ⟨eval_sound, eval_complete⟩

example {type value : Value n} {term : Term n} :
    (readTerm type value).Returns term ↔
      ReadsTerm type value term :=
  ⟨readTerm_sound, readTerm_complete⟩

example {left right : Value n} :
    (compareTypes left right).Returns () ↔
      Conversion.TypesAgree left right :=
  ⟨compareTypes_sound, compareTypes_complete⟩

example {context : SemanticContext n}
    {expression : Expr n} {output : Term n} :
    (normalize context expression).Returns output ↔
      NormalizesExpr context expression output :=
  normalizationSpecification
```

:::table +header
*
  * Function
  * Relation
  * Theorems
*
  * `eval`, `applyValue`
  * `Evaluates`, `Applies`
  * `eval_sound`, `eval_complete`, and the same for `applyValue`
*
  * `readType`, `readTerm`, `readNeutral`
  * `ReadsType`, `ReadsTerm`, `ReadsNeutral`
  * `readTerm_sound`, `readTerm_complete`, and the same for the other two
*
  * `compareTypes`, `compareValues`
  * `TypesAgree`, `ValuesAgree`
  * `compareTypes_sound`, `compareTypes_complete`, and the same for values
*
  * `synth`, `check`, `formType`, `formFamily`
  * the four typing relations
  * `checkerSound`, `checkerComplete`
*
  * `normalize`
  * `NormalizesExpr`
  * `normalizationSpecification`
:::

The theorem for comparison is where the `Bool` of the function meets
the proposition of the definition. `compareTypes` returns exactly when
`TypesAgree` holds.

The section on programs proved that the expression `x`, in a session
that has defined `x` as `0`, has the normal form `(the Nat zero)`, and
called the proof `x_normalizes`. The normalizer returns that term.

```lean
example :
    (normalize afterX (.var 0)).Returns (.the .nat .zero) :=
  normalizationSpecification.mpr x_normalizes
```

`.mpr` takes an equivalence from right to left, here from the relation
to the function.

# Programs

The runner has the two theorems as well. They are parts of the structure
`RunnerCorrect`, which the theorem `runnerCorrect` proves.

```lean
example {initial : Program.State n}
    {program : Program n m} {final : Program.State m}
    {outputs : List Program.Output} :
    runProgram initial program = .ok (final, outputs) ↔
      Program.Runs program initial final outputs :=
  runnerCorrect.specification

example {initial : Program.State n}
    {program : Program n m} :
    (∃ error, runProgram initial program = .error error) ↔
      ¬ ∃ final outputs,
        Program.Runs program initial final outputs :=
  runnerCorrect.rejection
```

The first says that the runner succeeds with a state and a list of
outputs exactly when the program runs to that state with these outputs.
The second says that it reports an error exactly when the program has no
run. The runner is an ordinary function with two possible results, so
there is no third case.

For the two programs of the section on programs this gives the
following. The session with `(define x 0)` and `x` had a run, with the
proof `session_runs`. The submission that defined `x` twice had none,
with the proof `definedTwice_fails`.

```lean
example :
    runProgram .empty sessionProgram
      = .ok (stateWithX, [outputX]) :=
  runnerCorrect.specification.mpr session_runs

example :
    ∃ error,
      runProgram .empty definedTwice = .error error :=
  runnerCorrect.rejection.mpr definedTwice_fails
```

The outermost relation of the second chapter was `Submission.Completes`.
It had a constructor for a program that runs and one for a program
without a run. The two parts above fit the two constructors, and
together they say that the runner always produces an outcome of that
relation.

```lean
example (initial : Program.State n)
    (program : Program n m) :
    match runProgram initial program with
    | .ok (final, outputs) =>
      Submission.Completes (.forms program)
        initial final outputs .committed
    | .error _ =>
      Submission.Completes (.forms program)
        initial initial [] .rejected :=
  runProgram_completes initial program
```

When the runner succeeds, the submission is committed with the final
state and the outputs. When it reports an error, the submission is
rejected, the state is the one from before, and nothing is printed.

# What the theorems leave open

Soundness and completeness compare the interpreter with the relations
of the second chapter, and they hold for every input. Two questions are
outside their reach.

They do not say that a function finishes. For an input without a
derivation the function may reject, or it may have no outcome, and the
theorems of this section cannot tell the two apart. The next section
closes this.

They also do not say that the relations are the right ones. The
definitions of the second chapter are what the theorems are measured
against. That those definitions describe the language we mean is not
something that Lean can check, and it is the reason why the second
chapter went through them one by one.
