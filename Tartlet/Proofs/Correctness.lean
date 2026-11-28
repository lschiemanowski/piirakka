import Tartlet.Proofs.ExecutableTyping
import Tartlet.Proofs.Statements

namespace Tartlet.Proofs

open Tartlet.Semantics Tartlet.Implementation

-- ANCHOR: checkerSound
theorem checkerSound : CheckerSound :=
  ⟨synth_sound, check_sound, formType_sound, formFamily_sound⟩
-- ANCHOR_END: checkerSound

-- ANCHOR: checkerComplete
theorem checkerComplete : CheckerComplete :=
  ⟨synth_complete, check_complete, formType_complete, formFamily_complete⟩
-- ANCHOR_END: checkerComplete

theorem normalizationSpecification {context : SemanticContext n} :
    (normalize context expression).Returns output ↔ NormalizesExpr context expression output :=
  ⟨normalize_sound, normalize_complete⟩

/-- The semantic rechecking property supplies an actual successful
    resubmission to the executable checker. -/
theorem NormalizationCorrect.executableRechecks {context : SemanticContext n}
    (correct : NormalizationCorrect) (wf : context.WellFormed)
    (typed : Synthesizes context expression term type)
    (normalized : (normalize context expression).Returns output) :
    ∃ checked, (synth context output.eraseLevels).Returns checked ∧
      Conversion.TypesAgree type checked.type := by
  obtain ⟨term, inferred, typedAgain, agrees⟩ := correct.rechecks wf typed normalized
  exact ⟨⟨term, inferred⟩, synth_complete typedAgain, agrees⟩

/-- A returned rejection excludes all derivations for the same checking call. -/
theorem check_rejection {context : SemanticContext n}
    (rejected : (check context expression expected).run = some (.error reason)) :
    ¬ Checks context expression expected term := by
  intro derivation
  have returned := check_complete derivation
  simp [Computation.Returns, rejected] at returned

/-- For a finished call, the checker rejects exactly when there is no
    semantic checking derivation. -/
theorem check_rejects_iff {context : SemanticContext n}
    (finished : (check context expression expected).Finishes) :
    (∃ reason, (check context expression expected).run = some (.error reason)) ↔
      ¬ ∃ term, Checks context expression expected term := by
  constructor
  · rintro ⟨_, rejected⟩ ⟨_, typed⟩
    exact check_rejection rejected typed
  · intro untypable
    obtain ⟨result, returned⟩ := finished
    cases result with
    | error reason => exact ⟨reason, returned⟩
    | ok term => exact (untypable ⟨term, check_sound returned⟩).elim

/-- Consistency rules out a successful checker call at `Absurd` in the empty context. -/
theorem noClosedAbsurd (consistent : Consistency) (expression : Expr 0) (term : Term 0) :
    ¬ (check .empty expression .absurd).Returns term :=
  fun run => consistent expression term (check_sound run)

theorem SessionConsistency.closed (consistent : SessionConsistency) : Consistency :=
  consistent Program.Runs.nil

/-- Session consistency rules out a successful checker call at `Absurd` in
    any state reached by a successful program from the empty state. -/
theorem noSessionAbsurd {state : Program.State n} (consistent : SessionConsistency)
    (run : Program.Runs program .empty state outputs) (expression : Expr n) (term : Term n) :
    ¬ (check state.context expression .absurd).Returns term :=
  fun checked => consistent run expression term (check_sound checked)

end Tartlet.Proofs
