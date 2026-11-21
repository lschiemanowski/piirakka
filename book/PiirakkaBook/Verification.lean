import VersoManual
import Tartlet.Proofs.ContextTermination
import Tartlet.Proofs.ContextCorrectness

open Verso.Genre Manual InlineLean
open Tartlet.Implementation Tartlet.Semantics Tartlet.Proofs

#doc (Manual) "What the core proofs establish" =>

The relations in `Tartlet/Semantics` describe the judgments. The executable
functions in `Tartlet/Implementation` compute results. The soundness and
completeness proofs relate the two for synthesis, checking, type formation,
and family formation. They quantify over scoped inputs and relate the exact
outputs, including elaborated terms and the levels inferred during formation.

```lean
#check checkerSound
#check checkerComplete
#check checkerTermination
#check normalizationCorrect
```

# Success, rejection, and termination

`Computation.Returns` describes a successful result. The soundness proof
follows the executable computation, extracting the evidence for the
premises of the semantic rule. The completeness proof proceeds by induction
on a typing derivation and uses the premises to build a successful
computation. The {ref "checking-a-successor"}[successor case] shows both
directions for a constructor that has a single recursive premise.

`Computation.Finishes` includes either success or a returned rejection.
`checkerTermination` proves that synthesis and type formation finish in a
well-formed semantic context. Checking and family formation also require
validity of the supplied type or domain. These hypotheses let the proof
construct a tracked representative of the context and justify the semantic
operations used by the checker. Correspondence with that representative
transfers the termination result back to the original inputs.

```lean
#check Computation.Returns
#check Computation.Finishes
#check SemanticContext.WellFormed.represented
```

# Correctness of normalization

`normalizationCorrect` packages four guarantees. The executable normalizer's
successful results agree with the annotated read-back judgment. An expression
that synthesizes in a well-formed context has a normalization result. Erasing
inferred levels from that result yields an expression that synthesizes a
convertible type in the same context. Normalizing that expression again
yields an equivalent annotated normal form.

```lean
#check NormalizationCorrect.specification
#check NormalizationCorrect.total
#check NormalizationCorrect.rechecks
#check NormalizationCorrect.roundTrip
```

The proof transfers the typing derivation to a tracked representative, uses
the tracked evidence for evaluation, conversion, and read-back there, and
transfers the normalization judgment back. Rechecking and the round trip
use the same context correspondence. The resubmission operation in these
theorems is `Syntax.eraseLevels`, which gives the checker scoped source
syntax. The conformance tests exercise the additional path through printing,
reading, and resolving text.
