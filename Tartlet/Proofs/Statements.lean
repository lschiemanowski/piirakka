import Tartlet.Semantics.Program
import Tartlet.Implementation.Program

/-!
# Correctness of the core operations

The contracts refer to the executable operations on scoped expressions.
Success means that the computation returns the given elaboration and
semantic results. Termination includes returning a rejection.

Soundness and completeness compare the operations with the raw judgments
on every scoped input. Termination and the metatheory of normalization
need additional assumptions about the context and supplied types.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics Tartlet.Implementation

/-- Every successful checker call gives a derivation with its exact results. -/
-- ANCHOR: CheckerSound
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
-- ANCHOR_END: CheckerSound

/-- Every typing derivation gives the exact results of a successful checker call. -/
-- ANCHOR: CheckerComplete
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
-- ANCHOR_END: CheckerComplete

/-- Every checker call on a well-formed context, with a valid supplied type
    where applicable, returns either success or a rejection. -/
-- ANCHOR: CheckerTermination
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
-- ANCHOR_END: CheckerTermination

/-- Every synthesizing expression in a well-formed context normalizes. -/
-- ANCHOR: NormalizationTotal
def NormalizationTotal : Prop :=
  ∀ {n} {context : SemanticContext n} {expression term type},
    context.WellFormed → Synthesizes context expression term type →
    ∃ output, (normalize context expression).Returns output
-- ANCHOR_END: NormalizationTotal

/-- The normalizer implements annotated read-back and yields results that
    can be submitted again. -/
-- ANCHOR: NormalizationCorrect
structure NormalizationCorrect : Prop where
-- ANCHOR_END: NormalizationCorrect
  /-- Successful results are exactly those of the normalization judgment. -/
  -- ANCHOR: NormalizationCorrect.specification
  specification :
    ∀ {n} {context : SemanticContext n} {expression output},
    (normalize context expression).Returns output ↔
      NormalizesExpr context expression output
  -- ANCHOR_END: NormalizationCorrect.specification
  -- ANCHOR: NormalizationCorrect.total
  total : NormalizationTotal
  -- ANCHOR_END: NormalizationCorrect.total
  /-- Submitting the output as source synthesizes a type convertible to the
      original type. Erasure lets the checker infer the levels anew. -/
  -- ANCHOR: NormalizationCorrect.rechecks
  rechecks :
    ∀ {n} {context : SemanticContext n} {expression term type output},
    context.WellFormed → Synthesizes context expression term type →
    (normalize context expression).Returns output →
    ∃ rechecked recheckedType,
      Synthesizes context output.eraseLevels rechecked recheckedType ∧
      Conversion.TypesAgree type recheckedType
  -- ANCHOR_END: NormalizationCorrect.rechecks
  /-- Normalizing the resubmitted output gives an equivalent annotated
      normal form in the same context. -/
  -- ANCHOR: NormalizationCorrect.roundTrip
  roundTrip :
    ∀ {n} {context : SemanticContext n} {expression output},
    context.WellFormed → (normalize context expression).Returns output →
    ∃ again,
      (normalize context output.eraseLevels).Returns again ∧
      NormalEq output again
  -- ANCHOR_END: NormalizationCorrect.roundTrip

/-- No expression in the empty context checks at `Absurd`. -/
-- ANCHOR: Consistency
def Consistency : Prop :=
  ∀ (expression : Expr 0) (term : Term 0),
    ¬ Checks SemanticContext.empty expression .absurd term
-- ANCHOR_END: Consistency

/-- No expression checks at `Absurd` in a session built from the empty state
    by successful forms. Such a session introduces only definitions. -/
-- ANCHOR: SessionConsistency
def SessionConsistency : Prop :=
  ∀ {n} {program : Program 0 n} {state : Program.State n} {outputs},
    Program.Runs program .empty state outputs →
    ∀ (expression : Expr n) (term : Term n),
      ¬ Checks state.context expression .absurd term
-- ANCHOR_END: SessionConsistency

/-- The runner implements the semantics of programs. -/
structure RunnerCorrect : Prop where
  /-- The successful results of the runner are exactly the runs of the
      program semantics. -/
  specification : ∀ {n m} {initial : Program.State n} {program : Program n m} {final outputs},
    runProgram initial program = .ok (final, outputs) ↔
      Program.Runs program initial final outputs
  /-- The runner reports an error exactly when the program has no run. -/
  rejection : ∀ {n m} {initial : Program.State n} {program : Program n m},
    (∃ error, runProgram initial program = .error error) ↔
      ¬ ∃ final outputs, Program.Runs program initial final outputs
  /-- From a well-formed state, every core computation of the runner
      returns, so no error is an unfinished computation. -/
  finishes : ∀ {n m} {initial : Program.State n} {program : Program n m} {error},
    initial.WellFormed → runProgram initial program = .error error →
    error.failure ≠ .unfinished

end Tartlet.Proofs
