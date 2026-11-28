import PiirakkaBook.Examples
import PiirakkaBook.Formalization.Programs
import Tartlet.Proofs.VerifiedSessions
import Tartlet.Proofs.ExecutableProgram

open Verso.Genre Manual InlineLean
open Verso.Code.External
open PiirakkaBook
open Tartlet.Semantics Tartlet.Implementation Tartlet.Proofs

set_option verso.exampleProject ".."
set_option verso.exampleModule "Tartlet.Proofs.Statements"

#doc (Manual) "Consistency" =>
%%%
tag := "consistency"
%%%

The first chapter introduced the type
{ref "trivial-absurd-atoms"}[`Absurd`] as the type without a constructor.
Read as a statement, it is the one that is false. That chapter also made
a promise. It said that no closed expression has the type `Absurd`, that
this is a theorem and not a rule, and that a later chapter would state
it. This is the section that does.

That a type has no constructor does not settle the matter. An element of
a type can be built in other ways: by applying a function, by taking a
pair apart, or by an induction. The first chapter defined a function
`zero-not-one` with the codomain `Absurd`, and an application of it has
the type `Absurd`. The theorem says that all these ways lead nowhere.

# What is at stake

Rule Ind-Absurd turns an element of `Absurd` into an element of any
type.

```tartlet (output := "(the (Pi ((x0 Absurd)) (= Nat 0 1)) (lambda (x0) (ind-Absurd (the Absurd x0) (= Nat 0 1))))")
(the (Pi ((x Absurd)) (= Nat 0 1))
  (lambda (x) (ind-Absurd x (= Nat 0 1))))
```

This function is accepted, and it is harmless as long as nothing can be
passed to it. If some expression `e` had the type `Absurd`, then
`(ind-Absurd e A)` would be an element of `A` for every type `A`. Every
equation would have a proof, the wrong ones included. A definition that
the checker accepts would then say nothing about its type, because
everything would be accepted at every type.

A language in which this cannot happen is called *consistent*.

# Closed expressions

```anchor Consistency
def Consistency : Prop :=
  ∀ (expression : Expr 0) (term : Term 0),
    ¬ Checks SemanticContext.empty expression .absurd term
```

The statement uses the relation `Checks` of the
{ref "typing"}[section on typing], with its four arguments.

:::table +header
*
  * In the statement
  * What it is
*
  * `SemanticContext.empty`
  * the context without entries
*
  * `expression : Expr 0`
  * an expression in the empty scope, so one without free variables
*
  * `.absurd`
  * the value of the type `Absurd`
*
  * `term : Term 0`
  * the term that the derivation would produce
:::

On paper it reads: there are no $`e` and $`t` such that $`e` checks
against $`\mathsf{Absurd}` in the empty context and elaborates to $`t`.
No expression is singled out. The statement is about all of them.

The interpreter rejects each attempt that one may think of.

```tartlet (error := "unexpected type or value")
(the Absurd sole)
```

```tartlet (error := "unexpected type or value")
(the Absurd (ind-Absurd sole Absurd))
```

The second attempt tries to make an element of `Absurd` out of an
element of `Absurd`, and it has to supply one to begin with. Examples of
this kind show that some attempts fail. The theorem covers the attempts
that nobody has thought of.

```lean
example (expression : Expr 0) (term : Term 0) :
    ¬ Checks .empty expression .absurd term :=
  consistency expression term
```

The statement is about the relation, and so about the rules. By
{ref "soundness"}[soundness] it carries over to the checker: the function
`check` does not return for the type `Absurd` in the empty context.

```lean
example (expression : Expr 0) (term : Term 0) :
    ¬ (check .empty expression .absurd).Returns
        term :=
  noClosedAbsurd consistency expression term
```

# Why the context matters

The statement names the empty context, and it would be false for
contexts in general. Inside the function above, `x` is a variable of
type `Absurd`, and there it is an element of `Absurd`.

```tartlet (output := "(the (Pi ((x0 Absurd)) Absurd) (lambda (x0) (the Absurd x0)))")
(the (Pi ((x Absurd)) Absurd) (lambda (x) x))
```

In Lean, the body of this function is checked in the context with one
variable of type `Absurd`. That context is well formed, since `Absurd`
is a type.

```lean
def assumingAbsurd : SemanticContext 1 :=
  SemanticContext.empty.bind .absurd

example : assumingAbsurd.WellFormed :=
  SemanticContext.WellFormed.bind
    (priorWellFormed := SemanticContext.WellFormed.empty)
    (typeValid :=
      ValidType.formed
        (FormsType.type
          Synthesizes.absurd Evaluates.absurd))
```

In it, the variable checks against `Absurd`. Rule Var gives its type,
and that type agrees with the expected one.

```lean
example :
    Checks assumingAbsurd (.var 0) .absurd (.var 0) :=
  Checks.conv (Synthesizes.var 0)
    ⟨_, _, ReadsType.absurd, ReadsType.absurd,
      NormalEq.refl _⟩
```

There is nothing wrong with this. A variable of type `Absurd` is an
assumption that something false holds, and under a false assumption
everything follows. Consistency says that `Absurd` has no element when
nothing is assumed. So the theorem cannot be about every well-formed
context. It has to be about contexts that contain no assumption.

# Sessions

The empty context is one such context. It is not the one that matters
most, because a session does not stay in it. After a few definitions the
context has entries, and the question is whether one of them can serve
as an assumption.

```anchor SessionConsistency
def SessionConsistency : Prop :=
  ∀ {n} {program : Program 0 n} {state : Program.State n} {outputs},
    Program.Runs program .empty state outputs →
    ∀ (expression : Expr n) (term : Term n),
      ¬ Checks state.context expression .absurd term
```

The statement is read in two halves.

* The first two lines describe a session. A program runs from the empty
  state to the state `state`, with some outputs. This is the relation
  `Program.Runs` of the {ref "programs"}[section on programs]. The
  program has `n` definitions, and the scope of the state has `n` names.
* The last two lines are consistency for that state. No expression in
  the scope of the session checks against `Absurd` in its context.

It holds because a session adds names in one way only. The form
`(define x e)` gives `x` the value of `e`, and `e` is an expression of
the session so far. Every name of a session stands for a value that was
computed. Tartlet has no form that brings a name into a session without
a value, which is what an assumption would be.

For the session of the second chapter, which defines `x` as `0`, the
theorem says the following. `session_runs` is the proof that its program
runs, and `afterX` is the context that it reaches.

```lean
example (expression : Expr 1) (term : Term 1) :
    ¬ Checks afterX expression .absurd term :=
  sessionConsistency session_runs expression term
```

The same can be said with the functions of the interpreter. Whatever
state the runner reaches from the empty state, the checker does not
return for `Absurd` in it.

```lean
example {program : Program 0 n}
    {state : Program.State n}
    {outputs : List Program.Output}
    (ran :
      runProgram .empty program = .ok (state, outputs))
    (expression : Expr n) (term : Term n) :
    ¬ (check state.context expression .absurd).Returns
        term :=
  noSessionAbsurd sessionConsistency
    (runnerCorrect.specification.mp ran)
    expression term
```

The statement for closed expressions is a special case. The program with
no forms runs from the empty state to the empty state, and for it the
theorem about sessions is the theorem about the empty context. This is
how the development proves it.

```anchor consistency (module := Tartlet.Proofs.VerifiedSessions)
theorem consistency : Consistency :=
  sessionConsistency.closed
```

# Why it holds

This chapter leaves the proofs to the last one. Here we make an
exception, because the argument is short once normalization is known,
and because it shows what normalization is good for.

```anchor sessionConsistency (module := Tartlet.Proofs.VerifiedSessions)
theorem sessionConsistency : SessionConsistency :=
  sessionConsistency_of_reachableNormalization normalizesInSession
```

`normalizesInSession` is the theorem of the
{ref "normalization"}[previous section] for the contexts of sessions: an
expression with a type has a normal form. The other name is the step
from there to consistency, and it goes as follows.

Suppose that an expression `e` checks against `Absurd` in a session.
Then `(the Absurd e)` synthesizes the type `Absurd`, so it has a normal
form. Its term evaluates to a value, and that value is read back at the
type `Absurd`.

The relation for read-back has one rule for this type. The
{ref "read-back"}[section on read-back] listed it in its table.

```anchor ReadsTerm.absurd (module := Tartlet.Semantics.ReadBack)
    | absurd (neutralRead : ReadsNeutral computation term) :
        ReadsTerm .absurd (.neutral .absurd computation) (.the .absurd term)
```

The value in the conclusion is `.neutral .absurd computation`. A value
of type `Absurd` can be read back only if it is neutral, which means
that it is a computation that is blocked on a variable without a value.
There is no other rule, because `Absurd` has no constructor.

A session has no variable without a value. The proof makes this exact
with the notion of a _closed_ value, which is a value that contains no
neutral anywhere, the environments of its closures included.

```lean
example : (Value.zero : Value 0).Closed := trivial

example :
    ¬ (Value.neutral .absurd (.var 0) : Value 1).Closed :=
  id
```

Two facts about closed values are needed. The values that a session has
stored are closed, and evaluation in an environment of closed values
gives a closed value.

```lean
example : afterX.values.Closed :=
  session_runs.closedEnvironment trivial

example {env : Environment n m} {term : Term m}
    {value : Value n}
    (evaluated : Evaluates env term value)
    (closed : env.Closed) :
    value.Closed :=
  evaluated.closed closed
```

So the value of `e` is closed. On the other hand it can be read back at
`Absurd`, and a value for which that is possible is not closed.

```lean
example {value : Value n} {term : Term n}
    (read : ReadsTerm .absurd value term) :
    ¬ value.Closed := by
  cases read
  all_goals exact id
```

The two cannot both be true, and so there is no such `e`.

The argument has three ingredients. Normalization provides a value and
its read-back. The rules of read-back say what a value of type `Absurd`
looks like. And the form of a session keeps such values out. Only the
first is hard, and it is the subject of the last chapter.

# What consistency says

The first chapter drew one consequence in advance. The function
`zero-not-one` has the type `(Pi ((p (= Nat 0 1))) Absurd)`. If a
session had a closed proof `p` of `(= Nat 0 1)`, then by rule App the
application `(zero-not-one p)` would have the type `Absurd`. By the
theorem there is no such expression, and so there is no such proof. In
this way consistency reaches beyond the one type that it names. Every
type from which a function into `Absurd` can be defined has no element
in a session. This last step is an argument on paper, and the
development does not state it as a theorem.

Three limits should be kept in mind.

* The theorem is about expressions without assumptions. Inside a
  `lambda` the body is checked under an assumption, and nothing is
  claimed there, as the example with `assumingAbsurd` showed.
* It does not say that every true statement has a proof in Tartlet. It
  says that a false one has none.
* It is proved in Lean. Its certainty is that of Lean's own logic and of
  the three axioms that the
  {ref "theorems"}[introduction to this chapter] names, and it rests on
  the definitions of the second chapter being the ones we mean.
