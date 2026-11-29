import PiirakkaBook.Examples
import PiirakkaBook.Formalization.Programs
import Tartlet.Proofs.VerifiedSessions

open Verso.Genre Manual InlineLean
open Verso.Code.External
open PiirakkaBook
open Tartlet.Semantics Tartlet.Implementation Tartlet.Proofs

set_option verso.exampleProject ".."
set_option verso.exampleModule "Tartlet.Proofs.VerifiedSessions"

#doc (Manual) "Consistency" =>
%%%
tag := "consistency-proof"
%%%

The {ref "consistency"}[theorem] says that no expression of a session
has the type `Absurd`. Of the four proofs of this chapter it is the
shortest, because normalization has done the work. The theorem in the
source shows this in its two lines.

```anchor sessionConsistency
theorem sessionConsistency : SessionConsistency :=
  sessionConsistency_of_reachableNormalization normalizesInSession
```

`normalizesInSession` is the theorem of the
{ref "normalization-proof"}[section on normalization] for the contexts
of sessions: an expression with a type has a normal form. The other name
is the step from there to consistency. It is a proof by contradiction,
and it goes as follows.

Suppose that an expression `e` checks against `Absurd` in a session.
Then `(the Absurd e)` synthesizes the type `Absurd`, and so it has a
normal form. That means two things. Its term evaluates to a value, and
this value can be read back at the type `Absurd`.

The relation for read-back has one rule for this type.

```anchor ReadsTerm.absurd (module := Tartlet.Semantics.ReadBack)
    | absurd (neutralRead : ReadsNeutral computation term) :
        ReadsTerm .absurd (.neutral .absurd computation) (.the .absurd term)
```

The value in the conclusion is `.neutral .absurd computation`. So a
value can be read back at `Absurd` only if it is neutral: a computation
that is blocked on a variable without a value. There is no rule for
anything else, because `Absurd` has no constructor.

A session has no variable without a value. Each of its names was
introduced by a definition, and stands for the value of an expression.
The proof makes this exact with the notion of a _closed_ value. A value
is closed when it contains no neutral anywhere, the environments of its
closures included.

Two facts are needed, and both are shown by an induction of the plain
kind. The values that a session has stored are closed, by induction over
the run of its program. And evaluation in an environment of closed
values gives a closed value, by induction over the derivation of the
evaluation.

```lean
example {env : Environment n m} {term : Term m}
    {value : Value n}
    (evaluated : Evaluates env term value)
    (closed : env.Closed) :
    value.Closed :=
  evaluated.closed closed
```

So the value of `e` is closed. It can also be read back at `Absurd`, and
a value for which that is possible is not closed.

```lean
example {value : Value n} {term : Term n}
    (read : ReadsTerm .absurd value term) :
    ¬ value.Closed := by
  cases read
  all_goals exact id
```

Both cannot be true, and so there is no such `e`.

The argument has three ingredients. Normalization provides a value and
its read-back. The rules of read-back say what a value of type `Absurd`
looks like. And the form of a session keeps such values out. Only the
first is hard.

The third is the one that depends on sessions. In a context with a
variable of type `Absurd`, that variable is a neutral value. The values
that the context has stored are then not closed, and the argument stops
at the first of the two facts. The
{ref "consistency"}[section on the theorem] gave this context as the
example in which `Absurd` has an element.

The proofs are in `Tartlet/Proofs`.

* `Consistency.lean` defines closed values, proves the two facts about
  them, and derives consistency from normalization.
* `VerifiedSessions.lean` proves normalization for the contexts of
  sessions, and with it `sessionConsistency` and `consistency`.
