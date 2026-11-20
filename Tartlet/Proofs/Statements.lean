import Tartlet.Semantics.Program
import Tartlet.Implementation.Check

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
structure CheckerSound : Prop where
  synthesis : ∀ {n} {context : SemanticContext n} {expression term type},
    (synth context expression).Returns ⟨term, type⟩ →
    Synthesizes context expression term type
  checking : ∀ {n} {context : SemanticContext n} {expression expected term},
    (check context expression expected).Returns term →
    Checks context expression expected term
  typeFormation : ∀ {n} {context : SemanticContext n} {expression term type level},
    (formType context expression).Returns ⟨term, type, level⟩ →
    FormsType context expression term type level
  familyFormation : ∀ {n} {context : SemanticContext n} {expression domain term motive level},
    (formFamily context expression domain).Returns ⟨term, motive, level⟩ →
    FormsFamily context expression domain term motive level

/-- Every typing derivation gives the exact results of a successful checker call. -/
structure CheckerComplete : Prop where
  synthesis : ∀ {n} {context : SemanticContext n} {expression term type},
    Synthesizes context expression term type →
    (synth context expression).Returns ⟨term, type⟩
  checking : ∀ {n} {context : SemanticContext n} {expression expected term},
    Checks context expression expected term →
    (check context expression expected).Returns term
  typeFormation : ∀ {n} {context : SemanticContext n} {expression term type level},
    FormsType context expression term type level →
    (formType context expression).Returns ⟨term, type, level⟩
  familyFormation : ∀ {n} {context : SemanticContext n} {expression domain term motive level},
    FormsFamily context expression domain term motive level →
    (formFamily context expression domain).Returns ⟨term, motive, level⟩

/-- Every checker call on a well-formed context, with a valid supplied type
    where applicable, returns either success or a rejection. -/
structure CheckerTermination : Prop where
  synthesis : ∀ {n} {context : SemanticContext n} (expression : Expr n),
    context.WellFormed → (synth context expression).Finishes
  checking : ∀ {n} {context : SemanticContext n} (expression : Expr n) {expected},
    context.WellFormed → ValidType context expected → (check context expression expected).Finishes
  typeFormation : ∀ {n} {context : SemanticContext n} (expression : Expr n),
    context.WellFormed → (formType context expression).Finishes
  familyFormation : ∀ {n} {context : SemanticContext n} (expression : Expr n) {domain},
    context.WellFormed → ValidType context domain → (formFamily context expression domain).Finishes

/-- Every synthesizing expression in a well-formed context normalizes. -/
def NormalizationTotal : Prop :=
  ∀ {n} {context : SemanticContext n} {expression term type},
    context.WellFormed → Synthesizes context expression term type →
    ∃ output, (normalize context expression).Returns output

/-- The normalizer implements annotated read-back and yields results that
    can be submitted again. -/
structure NormalizationCorrect : Prop where
  /-- Successful results are exactly those of the normalization judgment. -/
  specification : ∀ {n} {context : SemanticContext n} {expression output},
    (normalize context expression).Returns output ↔ NormalizesExpr context expression output
  total : NormalizationTotal
  /-- Submitting the output as source synthesizes a type convertible to the
      original type. Erasure lets the checker infer the levels anew. -/
  rechecks : ∀ {n} {context : SemanticContext n} {expression term type output},
    context.WellFormed → Synthesizes context expression term type →
    (normalize context expression).Returns output →
    ∃ rechecked recheckedType,
      Synthesizes context output.eraseLevels rechecked recheckedType ∧
      Conversion.TypesAgree type recheckedType
  /-- Normalizing the resubmitted output gives an equivalent annotated
      normal form in the same context. -/
  roundTrip : ∀ {n} {context : SemanticContext n} {expression output},
    context.WellFormed → (normalize context expression).Returns output →
    ∃ again, (normalize context output.eraseLevels).Returns again ∧ NormalEq output again

/-- No expression in the empty context checks at `Absurd`. -/
def Consistency : Prop :=
  ∀ (expression : Expr 0) (term : Term 0), ¬ Checks SemanticContext.empty expression .absurd term

/-- No expression checks at `Absurd` in a session built from the empty state
    by successful forms. Such a session introduces only definitions. -/
def SessionConsistency : Prop :=
  ∀ {n} {program : Program 0 n} {state : Program.State n} {outputs},
    Program.Runs program .empty state outputs →
    ∀ (expression : Expr n) (term : Term n), ¬ Checks state.context expression .absurd term

end Tartlet.Proofs
