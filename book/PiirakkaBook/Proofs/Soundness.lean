import PiirakkaBook.Examples
import Tartlet.Proofs.Correctness

open Verso.Genre Manual InlineLean
open PiirakkaBook
open Tartlet.Semantics Tartlet.Implementation Tartlet.Proofs

#doc (Manual) "Soundness and completeness" =>
%%%
tag := "soundness-proof"
%%%

The {ref "soundness"}[two theorems] say that a function of the
interpreter returns a result exactly when the relation of the second
chapter holds for that result. The two directions are proved by two
different inductions. What decides the induction is what one is given: a
derivation in one direction, and a call of a function in the other.

:::table +header
*
  * Direction
  * Completeness
  * Soundness
*
  * Given
  * a derivation
  * a call that returns
*
  * To show
  * the function returns the result of the derivation
  * there is a derivation for the result
*
  * Induction over
  * the derivation
  * the way in which the function is constructed
*
  * One case for each
  * rule
  * case of the function's definition
:::

Both directions rest on one lemma about `do` blocks.

```lean
example {computation : Computation α}
    {next : α → Computation β} {value : β} :
    (computation >>= next).Returns value ↔
      ∃ input, computation.Returns input ∧
        (next input).Returns value :=
  Computation.bind_returns
```

A block that runs `computation` and then `next` returns a value exactly
when the first part returns some `input`, and the rest returns the value
when it is given that input.

A rule of the second chapter has its premises one after the other. The
function for it has a `do` block with one line for each premise, as the
{ref "interpreter"}[section on the interpreter] showed side by side. The
lemma connects the two. Read from right to left, it builds a run that
returns from the runs of its lines. Read from left to right, it takes
such a run apart.

For completeness, a derivation is given. A derivation is a finite tree,
and Lean provides induction over it, with one case for each rule.

Take the rule for an application. It has three premises: the function
evaluates to a value `f`, the argument evaluates to a value `a`, and
applying `f` to `a` gives `v`. The induction hypotheses say that `eval`
returns `f` on the function, that it returns `a` on the argument, and
that `applyValue f a` returns `v`. The case of `eval` for an application
is a `do` block with these three lines. By the lemma, used from right to
left, the block returns `v`.

Every case goes like this one. In the source, one tactic proves all the
cases of the evaluator. This is what is gained by writing each function next to its
relation: completeness only asks that each rule can be replayed by the
case of the function that belongs to it.

For soundness, a call is given that returns, and a derivation has to be
found. There is no derivation yet to do induction over. Induction over the term
does not work either, for the reason for which Lean did not accept the
definition of `eval` as an ordinary recursion. When a closure is
applied, the evaluator goes on with the body of the closure, and that
body is not a part of the term.

What is left is the way in which `partial_fixpoint` constructs the
function. One can picture it as a sequence of approximations. The first
never returns. The second is the body of the definition with the first
in the place of the recursive calls, so it returns on variables and
constants. The third uses the second, and so on. The function `eval` is
the limit: it returns a value on an input when one of the approximations
does. This is the least fixed point of the
{ref "computations"}[section on computations].

The construction comes with a principle of induction, which Lean
generates for every such definition. To show that the function has a
property, two things are shown.

* _The step._ If some function has the property, then the body of the
  definition has it, with that function in the place of the recursive
  calls.
* _Admissibility._ The property passes from the approximations to the
  limit.

The property here is: whenever the function returns `value` on `env` and
`term`, the relation `Evaluates env term value` holds.

The step is done case by case, and the case for an application mirrors
the one above. The body is the `do` block with three lines, and we
suppose that it returns `v`. The lemma, used from left to right, gives
values `f` and `a` and three calls that return. By the assumption on the
function in the place of the recursive calls, each of the three has a
derivation. These are the three premises of the rule for application,
and the rule gives the derivation for `v`.

Admissibility holds for every property of the form "whenever the
function returns a value, then …". If the limit returns a value, an
approximation has returned the same value, and the property held for
it.

Not every property is of this kind. That the function finishes on some
input can be false for every early approximation and true for the limit.
So this principle cannot show that a function finishes, and soundness
does not need it to. For the self-application no approximation ever
returns, and there is nothing to show. That the functions finish needs a
different idea, and the other sections of this chapter are about it.

The proof in the {ref "termination"}[section on termination] that the
self-application has no outcome uses the same principle with another
property. That a function does not return on a given input is
admissible as well.

The functions of the interpreter call each other in layers, and the
proofs come in the same layers. Each uses the theorems of the layers
below it as lemmas.

:::table +header
*
  * Layer
  * Functions
  * File in `Tartlet/Proofs`
*
  * evaluation
  * `eval`, `applyValue`, and the eliminators
  * `ExecutableEvaluation.lean`
*
  * read-back
  * `readType`, `readTerm`, `readNeutral`
  * `ExecutableReadBack.lean`
*
  * comparison
  * `compareTypes`, `compareValues`
  * `ExecutableConversion.lean`
*
  * checking
  * `synth`, `check`, `formType`, `formFamily`, `normalize`
  * `ExecutableTyping.lean`
*
  * programs
  * `executeForm`, `runProgram`
  * `ExecutableProgram.lean`
:::

Evaluation, read-back, and checking are defined with
`partial_fixpoint`, and for each of them the two directions are the two
inductions of this section. The other two layers are simpler.
Comparison reads both sides back and compares the two terms with a
function that returns a `Bool`. That this function returns `true`
exactly when the relation `NormalEq` holds is shown by an ordinary
induction over the terms. The runner goes through the forms of a
program one by one, and its proof is an induction over the program.

The lemma about `do` blocks and its companions are in
`Computation.lean`. The theorems `checkerSound` and `checkerComplete`
of the third chapter collect the results for the checker, in
`Correctness.lean`.
