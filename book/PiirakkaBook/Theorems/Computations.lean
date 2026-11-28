import PiirakkaBook.Examples
import PiirakkaBook.Formalization.Evaluation
import Tartlet.Implementation.Evaluation

open Verso.Genre Manual InlineLean
open Verso.Code.External
open PiirakkaBook
open Tartlet.Semantics Tartlet.Implementation

set_option verso.exampleProject ".."
set_option verso.exampleModule "Tartlet.Implementation.Evaluation"

#doc (Manual) "Functions that may not return" =>
%%%
tag := "computations"
%%%

The relations of the second chapter are not programs. The interpreter is
made of functions, and a function in Lean has to return a result for
every input. The {ref "relations"}[first section] of that chapter said
that this is far from obvious for a type checker for Tartlet.

This section shows how the functions of the interpreter are written
without settling that question first. It also introduces the two words in
which the theorems speak about the result of a function: a computation
_returns_ a value, and a computation _finishes_.

# The problem

Take the relation `Evaluates env term value` of the
{ref "evaluation"}[section on evaluation]. A function for it would take
an environment and a term and return the value. There are two kinds of
term for which it has no value to return.

The first kind is a term whose evaluation gets stuck. The application of
`zero` to an argument is an example. No rule of `Applies` covers it, and
it has no derivation.

The second kind is a term whose evaluation does not end. The classic
example applies a function to itself.

```lean
def selfApplication : Term 0 :=
  .lam (.app (.var 0) (.var 0))

def omega : Term 0 :=
  .app selfApplication selfApplication
```

In Tartlet notation `omega` is
`((lambda (x) (x x)) (lambda (x) (x x)))`. Evaluating it applies the
closure of `(lambda (x) (x x))` to itself. That evaluates the body
`(x x)` with `x` as this same closure, which is the application that we
started with. A derivation of `Evaluates` is a finite tree, and no finite
tree contains itself. So `omega` has no value, and a function that
follows the rules would never come back.

The type checker does not let such a term through. A function that is
applied to itself would need a type that is its own domain.

```tartlet (error := "unexpected type or value")
(the (Pi ((x Nat)) Nat) (lambda (x) (x x)))
```

That does not help with writing the evaluator, though. `omega` is a
`Term 0`, the evaluator is a function on all terms, and Lean wants to
know what it returns for this one.

# Three outcomes

The functions of the interpreter do not return a value directly. They
return a `Computation`.

```anchor Computation
abbrev Computation (α : Type) := ExceptT Rejection Option α
```

```anchor Rejection
inductive Rejection where
  | cannotSynthesize
  | unexpectedShape
  | conversion
  deriving Repr, DecidableEq
```

`ExceptT Rejection Option α` is built from two types of Lean's library,
and it is the same as `Option (Except Rejection α)`. There are two
layers. The outer one is an `Option`, which is `some` outcome or `none`.
The inner one is an `Except`, which is `.ok` with a value or `.error`
with a rejection. Together they give three outcomes. The function `run`
takes a computation to this form.

:::table +header
*
  * `computation.run` is
  * The outcome
  * In words
*
  * `some (.ok value)`
  * a value
  * the function has a result
*
  * `some (.error rejection)`
  * a rejection
  * the function has decided that there is no result
*
  * `none`
  * nothing
  * the function did not come to an end
:::

The second and the third outcome answer the two kinds of term from above.
A stuck evaluation is a rejection. An evaluation that does not end is
`none`.

A rejection is an answer. The interpreter has looked at its input and
says no. There are three kinds, and the frontend prints a message for
each.

:::table +header
*
  * Rejection
  * It means
  * Message
*
  * `cannotSynthesize`
  * the expression has no synthesis rule
  * this expression needs a type annotation
*
  * `unexpectedShape`
  * a type or a value has the wrong form for the rule
  * unexpected type or value
*
  * `conversion`
  * two types or two values were compared and differ
  * types or values do not agree
:::

```tartlet (error := "this expression needs a type annotation")
zero
```

```tartlet (error := "unexpected type or value")
(the Nat (lambda (x) x))
```

```tartlet (error := "types or values do not agree")
(the (= Nat 0 1) same)
```

In the second example a `lambda` is checked against `Nat`, which is not
a function type. In the third the two sides of the equation have
different normal forms.

# Returns and finishes

The theorems do not mention `some`, `.ok`, and `.error`. They use two
definitions.

```anchor Returns
def Computation.Returns (computation : Computation α) (value : α) : Prop :=
  computation.run = some (.ok value)
```

```anchor Finishes
def Computation.Finishes (computation : Computation α) : Prop :=
  ∃ result, computation.run = some result
```

`computation.Returns value` says that the outcome is this value.
`computation.Finishes` says that there is an outcome: a value or a
rejection, and it does not say which.

:::table +header
*
  * The outcome is
  * `Returns value`
  * `Finishes`
*
  * the value
  * holds
  * holds
*
  * a rejection
  * does not hold
  * holds
*
  * nothing
  * does not hold
  * does not hold
:::

The three outcomes can be written down by hand. `pure` is the computation
that returns a value at once, and `throw` is the one that rejects at
once.

```lean
example : (pure 5 : Computation Nat).Returns 5 := rfl

example : (throw .conversion : Computation Nat).Finishes :=
  ⟨.error .conversion, rfl⟩

example :
    ¬ (throw .conversion : Computation Nat).Returns 5 := by
  intro returned
  cases returned
```

A rejection finishes, and it returns nothing. The computation without an
outcome neither finishes nor returns.

```lean
def noResult : Computation Nat := ExceptT.mk none

example : ¬ noResult.Finishes := by
  intro ⟨result, run⟩
  cases run
```

The theorems of this chapter are stated with these two words. Some say
what is true when a function returns. Others say that a function
finishes.

# Writing a computation

The smallest function of the interpreter takes the first component of a
pair. It is what `car` does to a value.

```anchor projectFirst
def projectFirst (pair : Value n) : Computation (Value n) :=
  match pair with
  | .pair first _ => pure first
  | .neutral (.sigma domain _) pair => pure (.neutral domain (.car pair))
  | _ => throw .unexpectedShape
```

The function takes a value and gives a computation of a value. It looks
at the form of its argument, and there are three cases.

:::table +header
*
  * The value is
  * Outcome
  * In Tartlet
*
  * a pair
  * returns the first component
  * `(car (cons a d))` computes to `a`
*
  * a neutral value of a pair type
  * returns the blocked `car`
  * `(car p)` for a variable `p` stays as it is
*
  * anything else
  * rejects
  * there is no rule
:::

The first two cases are the two constructors of the relation
`ProjectsFirst` of the second chapter. The third is new. Where the
relation has no rule, the function has to say something, and it rejects.

```lean
example :
    (projectFirst (n := 0)
      (.pair .zero (.add1 .zero))).Returns .zero :=
  rfl

example :
    (projectFirst (n := 0) .zero).run
      = some (.error .unexpectedShape) :=
  rfl
```

# One computation after another

Most functions of the interpreter use the results of other computations.
Lean has a notation for this, the `do` block. The following function is
not part of the interpreter. It adds the values of two computations.

```lean
def addBoth (left right : Computation Nat) :
    Computation Nat := do
  return (← left) + (← right)
```

Two pieces of the notation occur here.

* `← left` means: run the computation `left`, and use its value in this
  place.
* `return value` ends the block and returns the value. It is another way
  of writing `pure value`.

The code reads as if `left` and `right` always had a value. The `do`
block takes care of the other outcomes. If a computation behind an arrow
has no value, the block stops there and has the outcome of that
computation.

:::table +header
*
  * `left`
  * `right`
  * `addBoth left right`
*
  * returns `2`
  * returns `3`
  * returns `5`
*
  * rejects
  * anything
  * rejects in the same way
*
  * returns `2`
  * rejects
  * rejects in the same way
*
  * has no outcome
  * anything
  * has no outcome
:::

```lean
example : (addBoth (pure 2) (pure 3)).Returns 5 := rfl

example :
    (addBoth (throw .conversion) (pure 3)).run
      = some (.error .conversion) :=
  rfl

example :
    (addBoth (pure 2) (throw .conversion)).run
      = some (.error .conversion) :=
  rfl

example : (addBoth noResult (pure 3)).run = none := rfl
```

This is why the code of the interpreter is short. A rejection or a
missing outcome anywhere inside a function becomes the outcome of the
function, and no line of code says so.

# The evaluator

Here is the beginning of the evaluator.

```anchor eval
  def eval (env : Environment n m) (term : Term m) :
      Computation (Value n) := do
    match term with
    | .var index => pure (env.lookup index)
    | .universe level => pure (.universe level)
    | .the _ body => eval env body
    | .pi domain codomain =>
      return .pi (← eval env domain) (.syntax env codomain)
    | .lam body => pure (.lam (.syntax env body))
    | .app function argument =>
      applyValue (← eval env function) (← eval env argument)
```

`eval` takes an environment and a term, like the relation `Evaluates`,
and gives a computation of a value. It has a case for each form of term,
and each case is the constructor of `Evaluates` for that form, read as an
instruction.

:::table +header
*
  * Case
  * The function
  * The constructor of `Evaluates`
*
  * `.var index`
  * returns the value in the environment
  * `var`, which has no premise
*
  * `.lam body`
  * returns a closure
  * `lam`, which has no premise
*
  * `.app function argument`
  * evaluates both parts, then applies one value to the other
  * `app`, with its three premises
:::

In the case for an application, the two arrows are the first two premises
of the constructor `app`, and the call of `applyValue` is the third. The
function `applyValue` is the counterpart of the relation `Applies`.

```anchor applyValue
  def applyValue (function argument : Value n) : Computation (Value n) := do
    match function with
    | .lam (.syntax env body) => eval (env.extend argument) body
    | .neutral (.pi domain codomain) function =>
      let resultType ← applyValue (.lam codomain) argument
      return .neutral resultType (.app function ⟨domain, argument⟩)
    | _ => throw .unexpectedShape
  partial_fixpoint
```

Its first case is the constructor `beta`: the body of the closure is
evaluated in the environment of the closure, extended by the argument.
Its second case is the constructor `neutral`. The line with `let` and an
arrow runs a computation and gives its value the name `resultType`. The
third case rejects, as in `projectFirst`.

Take the expression `(identity zero)` of the second chapter again, in the
environment `withIdentity`, where `identity` is defined. Following the
code gives these calls.

1. `eval withIdentity (.app (.var 0) .zero)` is the case for an
   application. It makes the next three calls.
2. `eval withIdentity (.var 0)` returns the value of `identity`, a
   closure.
3. `eval withIdentity .zero` returns `.zero`.
4. `applyValue` gets the closure and `.zero`. It is the first case, and
   it evaluates the body of the closure.
5. `eval (.extend .empty .zero) (.var 0)` returns `.zero`.

These are the steps of the derivation that the
{ref "evaluation"}[section on evaluation] built by hand. Lean can carry
them out in a proof.

```lean
example :
    (eval withIdentity (.app (.var 0) .zero)).Returns
      .zero := by
  simp [eval, applyValue, Computation.Returns,
    withIdentity, identityValue, Environment.lookup]
```

The proof rewrites with the cases of the two functions until the outcome
is there.

# Recursion that Lean cannot check

`eval` and `applyValue` call themselves and each other. Lean accepts a
recursive function in the ordinary way only when it can see that the
recursion ends. The usual reason is that every recursive call is on a
part of the argument, which is smaller than the argument.

Most calls in `eval` are of this kind. `eval env function` is a call on a
part of the term `.app function argument`. One call is different. The
first case of `applyValue` calls `eval` on `body`. That body comes out of
a closure, which is a value. It is not a part of any term that the
function was given, and it can be larger than all of them.

The term `omega` from the beginning of this section shows that Lean's
caution is justified. Its two halves evaluate to the same closure.

```lean
def selfValue : Value 0 :=
  .lam (.syntax .empty (.app (.var 0) (.var 0)))
```

Following the code for `omega` gives three equations, and Lean checks
each of them.

```lean
example :
    eval .empty omega = applyValue selfValue selfValue := by
  simp [omega, selfApplication, selfValue, eval]

example :
    applyValue selfValue selfValue
      = eval (.extend .empty selfValue)
          (.app (.var 0) (.var 0)) := by
  simp [selfValue, applyValue]

example :
    eval (.extend .empty selfValue) (.app (.var 0) (.var 0))
      = applyValue selfValue selfValue := by
  simp [eval, Environment.lookup]
```

The third equation ends where the second began. The code says that
applying the closure to itself is the same as applying the closure to
itself, and following it further goes round in this circle. No outcome
is ever reached.

# What the keyword provides

Both definitions end with the keyword `partial_fixpoint`. With it, Lean
accepts a recursive definition without being shown that the recursion
ends. What it gives in return is a function with three properties.

* Every case of the definition is a true equation about the function.
  The examples above used these equations.
* If following the equations reaches an outcome after finitely many
  steps, that is the outcome of the function. This was the situation of
  `(identity zero)`.
* If following the equations never reaches an outcome, the outcome of the
  function is `none`. This is the situation of `omega`.

Lean can do this because a `Computation` has the outcome `none`. A
function that answers `none` wherever the recursion does not end
satisfies all the equations, and this is the function that Lean
constructs. In technical terms it is the least fixed point of the
equations, in an order in which `none` lies below every other outcome.

The construction has a condition. The definition must not turn a missing
outcome into an outcome: if a recursive call gives `none`, the function
may not go on and return a value anyway. A `do` block cannot do that, as
the last row of the table for `addBoth` showed, and Lean checks the
condition on its own.

Lean has an older keyword for the same purpose, `partial`. A function
that is declared with it is accepted as well, but its definition is
hidden from the logic, and nothing can be proved about it. With
`partial_fixpoint` the equations are there to be used, and every theorem
of this chapter rests on them.

The compiled program knows nothing of all this. Lean compiles `eval` to
ordinary recursive code, and on `omega` that code does not return
`none`. It does not return at all. `none` is the way in which the logic
speaks about a run that never ends. It is not a value that a running
program produces.

# What is left to prove

That `eval` can be defined says little about it. It may return a wrong
value, and it may fail to finish on a term that has a value. The next
sections state what excludes this.

* When a function of the interpreter returns, the result is the one that
  the relation of the second chapter describes, and the other way round.
  This is {ref "soundness"}[soundness and completeness].
* On the input that it gets from the checker, a function finishes. This
  is {ref "termination"}[termination], and it is the theorem that shows
  that `none` is never the outcome for a program that the interpreter
  accepts.
