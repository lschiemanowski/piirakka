import Tartlet.Proofs.TrackedContext

/-!
# Identity replay of a blocked computation

A blocked head keeps its stored type through evaluation. Its exact
identity replay follows the reflected variable and the replays of
each saved operand.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

theorem SpineOrigin.replay {context : SemanticContext n} {A : Value n} {head : Neutral n}
    (spine : SpineOrigin context A head) (operands : RuntimeSpine context head)
    (tracked : ReplayContext context) : OperandReplay context A (.neutral A head) :=
  match spine with
  | .var (slot := slot) found => by
    have value := tracked.computed.leftReevaluation.lookup slot
    rw [found] at value
    exact ⟨tracked.types.lookup slot, value⟩
  | .app prior _ _ applied => by
    cases operands with
    | app earlier _ argument =>
      have replay := prior.replay earlier tracked
      have value := replay.value
      cases replay.type with
      | pi _ closure =>
        exact ⟨applied.reevaluates applied (.lam closure) argument.value,
          Applies.reevaluates (.neutral applied) (.neutral applied) value argument.value⟩
  | .car prior _ => by
    cases operands with
    | car earlier =>
      have replay := prior.replay earlier tracked
      have value := replay.value
      cases replay.type with
      | sigma domain _ => exact ⟨domain, ProjectsFirst.reevaluates .neutral .neutral value⟩
  | .cdr prior _ applied => by
    cases operands with
    | cdr earlier =>
      have replay := prior.replay earlier tracked
      have value := replay.value
      cases replay.type with
      | sigma _ closure =>
        exact ⟨applied.reevaluates applied (.lam closure) (ProjectsFirst.reevaluates .neutral .neutral value),
          ProjectsSecond.reevaluates (.neutral applied) (.neutral applied) value⟩
  | .indAbsurd prior _ _ => by
    cases operands with
    | indAbsurd earlier _ code =>
      have value := (prior.replay earlier tracked).value
      cases value with
      | neutral resumed => exact ⟨code.value, .neutral (.indAbsurd resumed code.value)⟩
  | .indNat (level := level) prior _ _ _ _ atZero atTarget => by
    cases operands with
    | indNat earlier _ motive _ base _ step =>
      have value := (prior.replay earlier tracked).value
      exact ⟨atTarget.reevaluates atTarget motive.value value,
        Inducts.reevaluates (.neutral (level := level) atZero atTarget) (.neutral (level := level) atZero atTarget)
          value motive.value base.value step.value⟩
  | .replace (level := level) prior _ _ _ atLeft atRight => by
    cases operands with
    | replace earlier _ motive _ base =>
      have replay := prior.replay earlier tracked
      have value := replay.value
      cases replay.type with
      | eq _ _ finish =>
        exact ⟨atRight.reevaluates atRight motive.value finish,
          Transports.reevaluates (.neutral (level := level) atLeft atRight) (.neutral (level := level) atLeft atRight)
            value motive.value base.value⟩
termination_by structural spine

theorem SpineOrigin.trackedOperand {context : SemanticContext n} {A : Value n} {head : Neutral n}
    (spine : SpineOrigin context A head) (operands : RuntimeSpine context head)
    (tracked : ReplayContext context) (stable : StableOperand context A (.neutral A head)) :
    TrackedOperand context A (.neutral A head) :=
  let replay := spine.replay operands tracked
  ⟨stable, .neutral spine stable replay operands, replay.type, replay.value⟩

end Tartlet.Proofs
