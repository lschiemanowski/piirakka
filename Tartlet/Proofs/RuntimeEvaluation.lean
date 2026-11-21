import Tartlet.Proofs.InductionOrigins
import Tartlet.Proofs.TransportOrigins

/-!
# Evaluation preserves typing origins

The trace induction combines the proofs for ordinary evaluation,
natural induction, and equality transport.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

theorem Evaluates.termOrigins {context : SemanticContext n} {env : Environment n slots}
    (computed : ContextComputation context) (run : Evaluates env term value) :
    TermOrigins context env term value := by
  apply Evaluates.termOrigins_of_inductiveEliminations computed _ run
  constructor
  · intro _ _ _ _ _ _ _ _ _ _ _ _ target motive base step induction earlier _ evaluated
    exact SynthesizedInCapture.induction (targetRun := target) (motiveRun := motive)
      (baseRun := base) (stepRun := step) (run := induction) computed earlier evaluated
  · intro _ _ _ _ _ _ _ _ _ _ proof motive base transport earlier _ evaluated
    exact SynthesizedInCapture.transport (proofRun := proof) (motiveRun := motive)
      (baseRun := base) (run := transport) computed earlier evaluated

theorem SynthesizedInCapture.trackEvaluation {context : SemanticContext n} {env : Environment n slots}
    (evaluated : SynthesizedInCapture context env term value type) (computed : ContextComputation context) :
    TrackedOperand context type value := by
  apply evaluated.track
  cases evaluated with
  | synthesized capture fixed saved typing comparisons replay run =>
    exact (Evaluates.termOrigins computed run).synthesize
      (.synthesized capture fixed saved typing comparisons replay run)

theorem CheckedInCapture.trackEvaluation {context : SemanticContext n} {env : Environment n slots}
    (evaluated : CheckedInCapture context env term value type) (computed : ContextComputation context) :
    TrackedOperand context type value := by
  apply evaluated.track
  cases evaluated with
  | checked capture fixed saved typing comparisons stable replay run =>
    exact (Evaluates.termOrigins computed run).check
      (.checked capture fixed saved typing comparisons stable replay run)

end Tartlet.Proofs
