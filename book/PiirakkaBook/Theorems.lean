import VersoManual
import Tartlet.Proofs
import PiirakkaBook.Theorems.Computations
import PiirakkaBook.Theorems.Interpreter
import PiirakkaBook.Theorems.Soundness
import PiirakkaBook.Theorems.Termination
import PiirakkaBook.Theorems.Normalization
import PiirakkaBook.Theorems.Consistency

open Verso.Genre Manual InlineLean
open Tartlet.Proofs
open Lean.Elab.Tactic.GuardMsgs.WhitespaceMode (lax)

#doc (Manual) "The interpreter and its theorems" =>
%%%
tag := "theorems"
%%%

The second chapter said what Tartlet means, and nothing in it can be run.
In this chapter we turn to the program. It is an evaluator, a function for
read-back, a type checker, and a runner for sessions, all written in Lean.
Then we state what has been proved about them.

You will see each theorem as a Lean statement, with a guide to reading it
and with an example of what it says about a particular expression. The
statements are short. Most of them say that a function of the interpreter
and a relation of the second chapter agree.

We do not prove anything in this chapter either. The proofs are long, and
the last chapter gives an account of how they go. Here the aim is that you
can read the theorems and judge what they promise.

The following table lists the theorems. It shows where the chapter is
going, and you can come back to it to find a statement again.

:::table +header
*
  * Theorem
  * What it says
  * Section
*
  * `checkerSound`, `checkerComplete`
  * the checker returns exactly what the typing rules derive
  * {ref "soundness"}[Soundness and completeness]
*
  * `eval_sound`, `eval_complete`, and the like
  * the same for evaluation, read-back, comparison, and the normalizer
  * {ref "soundness"}[Soundness and completeness]
*
  * `runnerCorrect`
  * the runner produces the outcome that the rules for programs give,
    and from a well-formed state it never reports an unfinished
    computation
  * {ref "soundness"}[Soundness and completeness],
    {ref "termination"}[Termination]
*
  * `checkerTermination`, `normalizerFinishes`
  * in a well-formed context the checker and the normalizer finish
  * {ref "termination"}[Termination]
*
  * `normalizationCorrect`
  * an expression with a type has a normal form, the normal form has
    that type, and it is its own normal form
  * {ref "normalization"}[Normalization]
*
  * `synthesisPreservation`
  * the value of an expression has the type of the expression
  * {ref "normalization"}[Normalization]
*
  * `sessionConsistency`, `consistency`
  * no expression of a session has the type `Absurd`
  * {ref "consistency"}[Consistency]
:::

All of these are proved in Lean, in the directory `Tartlet/Proofs`, and
Lean checks the proofs whenever the project is built. Lean has a command
that shows the axioms on which a theorem depends, its own and those of
every theorem that it uses.

```lean (name := axiomsOfConsistency)
#print axioms sessionConsistency
```

```leanOutput axiomsOfConsistency (whitespace := lax)
'Tartlet.Proofs.sessionConsistency' depends on axioms:
[propext, Classical.choice, Quot.sound]
```

These three are the standard axioms of Lean, and its own library uses
them throughout. `propext` and `Quot.sound` are about the equality of
propositions and of quotients, and `Classical.choice` gives classical
logic. The output is the same for every theorem of the table. The
development adds no axiom of its own. A proof with a gap would also show
here, because Lean lists it as a dependency on the axiom `sorryAx`.

{include 1 PiirakkaBook.Theorems.Computations}

{include 1 PiirakkaBook.Theorems.Interpreter}

{include 1 PiirakkaBook.Theorems.Soundness}

{include 1 PiirakkaBook.Theorems.Termination}

{include 1 PiirakkaBook.Theorems.Normalization}

{include 1 PiirakkaBook.Theorems.Consistency}
