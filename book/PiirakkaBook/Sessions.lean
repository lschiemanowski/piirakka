import PiirakkaBook.Examples
import Tartlet.Proofs.Correctness
import Tartlet.Proofs.Program
import Tartlet.Proofs.VerifiedSessions

open Verso.Genre Manual InlineLean
open PiirakkaBook
open Tartlet.Semantics Tartlet.Proofs

#doc (Manual) "Programs and sessions" =>

The frontend resolves a list of input forms to a `Program n m`, where `n`
is the starting scope size and `m` is the scope size after the batch.
A successful expression form returns a normalized result. A successful
definition form synthesizes the type of its body, evaluates it, and extends
the context with the type and value. Subsequent forms can use that binding.

```tartlet (output := "2")
(define one 1)
(the Nat (add1 one))
```

The implementation buffers results while running a batch. The caller receives
the new session and its output only after all forms succeed. At the level of
the program judgments, a successful run preserves context well-formedness
and distinct top-level names. The submission judgment also accounts for
failed batches by retaining the initial state.

```lean
#check Program.Runs.preservesWellFormed
#check Submission.Completes.preservesWellFormed
```

# Consistency in reachable sessions

`sessionConsistency` applies after any successful program from the empty
state. It rules out a checking derivation at `Absurd` in the resulting
context. Checker soundness then rules out a successful executable check at
that type.

```lean
#check normalizesInSession
#check sessionConsistency
#check noSessionAbsurd
```

For the core argument, suppose a term checks at `Absurd`. An annotation
would let that term synthesize, so it would have an annotated normal form.
Read-back at `Absurd` requires a neutral. But the session starts with an empty
environment, and every successful definition adds a value evaluated in that
closed environment. Evaluation there produces a closed value, ruling out
that neutral and contradicting the assumption.

The repository's `lake test` command exercises the reader and printer,
round trips through text, rollback, and both CLI modes. Those tests run
concrete submissions through the interface used by readers of this book.
