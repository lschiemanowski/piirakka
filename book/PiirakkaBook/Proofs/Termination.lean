import PiirakkaBook.Examples
import Tartlet.Proofs.ContextTermination

open Verso.Genre Manual InlineLean
open PiirakkaBook
open Tartlet.Semantics Tartlet.Implementation Tartlet.Proofs

#doc (Manual) "Termination" =>
%%%
tag := "termination-proof"
%%%

The {ref "termination"}[theorem] says that the checker finishes on every
expression, when the context is well formed and the expected type is
valid. A call of the checker consists of steps of two kinds. Some are
calls of the checker itself, on parts of the expression. The others are
evaluations, applications of closures, and read-backs. The proof treats
the two kinds in different ways, and it uses both of the previous
sections for the second.

The evaluator follows the body of a closure, wherever that leads. The
checker is different. Its recursion follows the expression that it was
given. Almost every call of `synth`, `check`, `formType`, or
`formFamily` from inside one of these four is on a part of the
expression.

There is one kind of exception. When no rule for checking applies,
`check` calls `synth` on the same expression and compares the types, and
the two functions for forming types fall back on `synth` in the same
way. The expression stays the same in such a call, but the call goes to
`synth`, and `synth` never calls one of the other three on its own
expression.

So there is a number that goes down in every recursive call: twice the
size of the expression for `synth`, and twice the size plus one for the
other three. The proof is an ordinary induction on this number.

A case of the checker is a `do` block, and the proof goes through it
line by line with the following lemma.

```lean
example {computation : Computation α}
    {next : α → Computation β}
    (finished : computation.Finishes)
    (continues : ∀ value,
      computation.Returns value →
        (next value).Finishes) :
    (computation >>= next).Finishes :=
  bind_finishes finished continues
```

A block finishes when its first step finishes and when, for every value
that the first step returns, the rest finishes. If the first step
rejects, the block rejects, and a rejection finishes. So at each line
only one thing has to be shown: the step finishes. What it returns, if
it returns, can be assumed for the lines after it.

For a recursive call the induction hypothesis says that it finishes. For
the other steps the argument has three parts, and each is a result from
elsewhere.

* By {ref "soundness-proof"}[soundness], what an earlier line has
  returned has a derivation.
* By the {ref "normalization-proof"}[previous section], a term with a
  derivation has a value, a valid type can be read back, and the
  codomain of a function type can be applied to a value of its domain.
  These are statements that a relation holds for some result.
* By completeness, the function then returns that result. A function
  that returns finishes.

The case of `synth` for an application `(f a)` shows all of it.

:::table +header
*
  * Step
  * It finishes because
*
  * synthesize a type for `f`
  * induction, on a part of the expression
*
  * test that the type is a function type
  * a test finishes, and so does the rejection if it fails
*
  * check `a` against the domain
  * induction, on a part of the expression
*
  * evaluate the term of `a`
  * it was returned by `check`, so it has a derivation, so it has a
    value, so `eval` returns
*
  * apply the codomain to that value
  * the value belongs to the domain, so the application has a result,
    so `applyClosure` returns
:::

The induction hypothesis is the theorem itself, with its assumptions. To
use it for a recursive call, the call has to meet them. In the third row
of the table the checker passes the domain of the function type on as
the expected type, and the hypothesis asks that this is a valid type. In
the case of a `lambda` the checker extends the context by the domain,
and the hypothesis asks that the extended context is well formed.

So the proof needs to know that the types which the checker computes on
its way are valid. Two facts provide this. A type that is synthesized in
a well-formed context is valid. And the parts of a valid function type
are valid: its domain, and its codomain at every value of the domain.
They are proved with the record of origins that the previous section
described.

This also explains the form of the theorem. The assumption `ValidType`
is not there to exclude odd inputs. It is what the induction has to
carry from each call to the next. The
{ref "termination"}[section on the theorem] showed a call without it
that does not finish.

Nothing in the argument uses that the expression has a type. At every
line there are two possibilities. The step rejects, and the call is
over. Or it returns, and what it returned has a derivation, so that the
next line can be treated. The checker never evaluates anything that it
has not accepted before. An expression that is wrong somewhere is
followed up to that place and rejected there.

The normalizer begins with `synth`, which finishes. If it returns, the
expression has a type, and the theorem on normalization says that the
remaining three steps return. The runner calls `synth`, `eval`, and
`normalize` on the state of a session. That state is well formed, so
each call finishes, and the failure `unfinished` does not occur.

The proofs are in `Tartlet/Proofs`.

* `Termination.lean` has the lemmas about `do` blocks and the induction,
  stated with the facts about evaluation and validity as assumptions.
* `TypeValidity.lean` states the two facts about valid types, and
  `ContextIntroductions.lean` proves them.
* `ContextTermination.lean` carries out the induction for well-formed
  contexts, and proves `checkerTermination` and `normalizerFinishes`.
* `ExecutableProgram.lean` has the part about the runner.
