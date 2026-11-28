import Tartlet.Proofs.Consistency
import Tartlet.Proofs.VerifiedJudgments

/-!
# Normalization and consistency of reachable sessions

A successful definition adds its tracked type and value to the
session. The closed empty session therefore gives tracked inputs
to every subsequent synthesis and normalization.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics Tartlet.Implementation

theorem TrackedContext.normalizes {context : SemanticContext n} (tracked : TrackedContext context)
    (typed : Synthesizes context expression term type) :
    ∃ output, (normalize context expression).Returns output :=
  let verified := (TypingDerivation.synth typed).verified tracked
  tracked.computed.normalizesAtReplay verified.output.replay typed verified.comparisons

theorem _root_.Tartlet.Semantics.Context.WellFormed.tracked {context : SemanticContext n}
    (wellFormed : Context.WellFormed telescope context) : TrackedContext context := by
  induction wellFormed with
  | empty => exact TrackedContext.empty
  | bind _ formation tracked =>
    have verified := (TypingDerivation.formation formation).verified tracked
    exact tracked.bind verified.output.asType (formation.evaluates.supported tracked.valueSupport)
  | define _ formation body evaluated tracked =>
    have formed := (TypingDerivation.formation formation).verified tracked
    have supported := formation.evaluates.supported tracked.valueSupport
    have checked := (TypingDerivation.check body).verified ⟨tracked, formed.output.asType, supported⟩
    exact tracked.define formed.output.asType (tracked.trackCheck body checked.comparisons formed.output.asType evaluated)
      supported (evaluated.supported tracked.valueSupport)

theorem normalizesInTelescope {context : SemanticContext n}
    (wellFormed : Context.WellFormed telescope context) (typing : Synthesizes context expression term type) :
    ∃ output, (normalize context expression).Returns output :=
  wellFormed.tracked.normalizes typing

theorem _root_.Tartlet.Semantics.Form.Executes.preservesTracking {initial : Program.State n}
    {final : Program.State m}
    (ran : Form.Executes form initial final output) (tracked : TrackedContext initial.context) :
    TrackedContext final.context := by
  cases ran with
  | expression => exact tracked
  | define _ synthesis evaluation =>
    let verified := (TypingDerivation.synth synthesis).verified tracked
    exact tracked.define verified.output (tracked.trackSynthesis synthesis verified.comparisons evaluation)
      (synthesis.supportedType tracked.typeSupport tracked.valueSupport)
      (evaluation.supported tracked.valueSupport)

theorem _root_.Tartlet.Semantics.Program.Runs.preservesTracking {initial : Program.State n}
    {final : Program.State m}
    (run : Program.Runs program initial final outputs) (tracked : TrackedContext initial.context) :
    TrackedContext final.context := by
  induction run with
  | nil => exact tracked
  | cons first _ ih => exact ih (first.preservesTracking tracked)

theorem normalizesInSession {program : Program 0 n} {state : Program.State n}
    (run : Program.Runs program .empty state outputs)
    (typing : Synthesizes state.context expression term type) :
    ∃ output, (normalize state.context expression).Returns output :=
  (run.preservesTracking TrackedContext.empty).normalizes typing

-- ANCHOR: sessionConsistency
theorem sessionConsistency : SessionConsistency :=
  sessionConsistency_of_reachableNormalization normalizesInSession
-- ANCHOR_END: sessionConsistency

-- ANCHOR: consistency
theorem consistency : Consistency :=
  sessionConsistency.closed
-- ANCHOR_END: consistency

end Tartlet.Proofs
