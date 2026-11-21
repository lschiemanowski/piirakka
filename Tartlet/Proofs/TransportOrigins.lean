import Tartlet.Proofs.EvaluationOrigins
import Tartlet.Proofs.TrackedOperands

/-!
# Origins of equality transport

Transport along reflexivity returns the base at a convertible fiber.
Blocked transport stores its motive and base using the endpoints of
the neutral's declared equality. These can differ from the endpoints
in the type at which the caller uses the proof.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

theorem StableOperand.reflexiveEndpoints {context : SemanticContext n} {A a b : Value n}
    (proof : StableOperand context (.eq A a b) .same) :
    DiagonalValueComparison context context A A a b := by
  intro _ _ _ _ _ _ _ _ sub _ lhs rhs atA atB
  obtain ⟨_, _, proofL, proofR, _, _, _, _, left, right, model, member⟩ := proof sub
  cases proofL
  cases proofR
  cases left with
  | eq leftCarrier startL finishL =>
    cases right with
    | eq rightCarrier startR finishR =>
      cases lhs.deterministic leftCarrier
      cases rhs.deterministic rightCarrier
      cases atA.deterministic startL
      cases atB.deterministic finishR
      cases model with
      | eq carrier _initial _final =>
        change EqualityEvidence _ _ _ _ _ _ _ _ _ at member
        simp only [Value.rename_id] at member
        cases member with
        | same forward _backward => exact ⟨_, _, carrier, forward⟩

private theorem DiagonalMotiveComparison.sameValue {context : SemanticContext n} {A D M : Value n}
    (motive : StableOperand context (.pi A (.constant (.universe level))) M)
    (domains : DiagonalTypeComparison context context A D) :
    DiagonalMotiveComparison context context A D M M level :=
  DiagonalMotiveComparison.of_values (DiagonalValueComparison.same_replay motive
    (DiagonalTypeComparison.motiveType domains level) (fun left right => left.deterministic right))

theorem _root_.Tartlet.Semantics.Transports.origin {context : SemanticContext n}
    {A a b p M base result : Value n}
    (run : Transports p M base level result)
    (proof : TrackedOperand context (.eq A a b) p)
    (motive : TrackedOperand context (.pi A (.constant (.universe level))) M)
    (start : Applies M a X) (finish : Applies M b Y)
    (input : TrackedOperand context X base) (output : StableOperand context Y result) :
    RuntimeOrigin context Y result := by
  have equality : StableType context (.eq A a b) := StableOperand.type proof.stable
  have atStart : StableOperand context A a := StableType.equalityLeft equality
  have atFinish : StableOperand context A b := StableType.equalityRight equality
  cases run with
  | same =>
    have domains : DiagonalTypeComparison context context A A :=
      DiagonalTypeComparison.identical (StableType.equalityCarrier equality)
    have fibers : DiagonalTypeComparison context context X Y :=
      DiagonalMotiveComparison.fiber atStart atFinish motive.stable motive.stable
        (StableOperand.reflexiveEndpoints proof.stable)
        (DiagonalMotiveComparison.sameValue motive.stable domains) start finish
    exact .converted input.origin (StableOperand.type input.stable) (StableOperand.type output) fibers
  | neutral atStoredStart atStoredFinish =>
    obtain ⟨⟨spine, storedType, typeCast⟩, stored, replay, saved⟩ := proof.origin.neutralView
    have domains : DiagonalTypeComparison context context _ A :=
      DiagonalTypeComparison.equalityCarrier storedType equality typeCast
    have cast := StableOperand.convert motive.stable (StableType.motiveType (StableType.equalityCarrier storedType) level)
    have storedMotive : StableOperand context _ M := cast (DiagonalTypeComparison.motiveType domains.symm level)
    have savedMotive := RuntimeOrigin.converted motive.origin (StableOperand.type motive.stable)
      (StableOperand.type storedMotive) (DiagonalTypeComparison.motiveType domains.symm level)
    have starts : DiagonalTypeComparison context context X _ :=
      DiagonalMotiveComparison.fiber atStart (StableType.equalityLeft storedType) motive.stable storedMotive
        (DiagonalTypeComparison.equalityLeft equality storedType typeCast.symm)
        (DiagonalMotiveComparison.sameValue motive.stable domains.symm) start atStoredStart
    have ends : DiagonalTypeComparison context context _ Y :=
      DiagonalMotiveComparison.fiber (StableType.equalityRight storedType) atFinish storedMotive motive.stable
        (DiagonalTypeComparison.equalityRight storedType equality typeCast)
        (DiagonalMotiveComparison.sameValue storedMotive domains) atStoredFinish finish
    have savedBaseType : StableType context _ :=
      fun sub => (storedMotive sub).motiveFiber (StableType.equalityLeft storedType sub) atStoredStart
    have savedResultType : StableType context _ :=
      fun sub => (storedMotive sub).motiveFiber (StableType.equalityRight storedType sub) atStoredFinish
    have savedBase := RuntimeOrigin.converted input.origin (StableOperand.type input.stable) savedBaseType starts
    have proofReplay := replay.value
    cases replay.type with
    | eq carrier left right =>
      have origin := RuntimeOrigin.neutral
        (.replace spine stored storedMotive (StableOperand.convert input.stable savedBaseType starts)
          atStoredStart atStoredFinish)
        (StableOperand.convert output savedResultType ends.symm)
        ⟨atStoredFinish.reevaluates atStoredFinish motive.valueReplay right,
          Transports.reevaluates (.neutral (level := level) atStoredStart atStoredFinish)
            (.neutral (level := level) atStoredStart atStoredFinish) proofReplay motive.valueReplay input.valueReplay⟩
        (.replace saved savedMotive ⟨.pi carrier (.syntax (.extend .empty .universe)), motive.valueReplay⟩
          savedBase ⟨atStoredStart.reevaluates atStoredStart motive.valueReplay left, input.valueReplay⟩)
      exact .converted origin savedResultType (StableOperand.type output) ends

theorem SynthesizedInCapture.transport {context : SemanticContext n} {env : Environment n slots}
    {proofRun : Evaluates env proof p} {motiveRun : Evaluates env motive M}
    {baseRun : Evaluates env base b} {run : Transports p M b level value}
    (computed : ContextComputation context)
    (earlier : EvaluationTrace.EarlierTermOrigins (context := context) (.term (.replace level proofRun motiveRun baseRun run)))
    (evaluated : SynthesizedInCapture context env (.replace proof motive base level) value expected) :
    RuntimeOrigin context expected value := by
  have output : StableOperand context expected value := evaluated.stableOperand
  cases evaluated with
  | synthesized capture fixed saved typing comparisons outputReplay _ =>
    cases typing with
    | replace proofTyped motiveFormed oldStart baseTyped oldFinish =>
      have proofKnown := comparisons.forChild
        (.replaceProof (p := proofTyped) (M := motiveFormed) (start := oldStart) (b := baseTyped) (finish := oldFinish))
      have motiveKnown := comparisons.forChild
        (.replaceMotive (p := proofTyped) (M := motiveFormed) (start := oldStart) (b := baseTyped) (finish := oldFinish))
      have baseKnown := comparisons.forChild
        (.replaceBase (p := proofTyped) (M := motiveFormed) (start := oldStart) (b := baseTyped) (finish := oldFinish))
      obtain ⟨_, _, _, _, _, _, _, _, proofReplay, _, _, _⟩ :=
        proofTyped.relatedEvaluation proofKnown (capture.atIdentity computed fixed)
      cases proofReplay with
      | eq carrierReplay startReplay finishReplay =>
        have proofEvaluation := SynthesizedInCapture.synthesized capture fixed saved proofTyped proofKnown
          (.eq carrierReplay startReplay finishReplay) proofRun
        have trackedProof := proofEvaluation.track
          ((earlier (.single (.transportProof (proof := proofRun) (motive := motiveRun)
            (base := baseRun) (run := run)))).synthesize proofEvaluation)
        have trackedMotive := capture.trackMotive fixed saved motiveFormed motiveKnown
          (StableType.equalityCarrier (proofTyped.stableTypeOfComparisons proofKnown)) carrierReplay motiveRun computed
          ((earlier (.single (.transportMotive (proof := proofRun) (motive := motiveRun)
            (base := baseRun) (run := run)))).synthesize)
        have carrierFixed := carrierReplay.factor carrierReplay fixed
        have motiveFixed := trackedMotive.valueReplay
        obtain ⟨_, atStart⟩ := StableOperand.motiveApplies trackedMotive.stable
          (StableType.equalityLeft (StableOperand.type trackedProof.stable)) computed carrierFixed
          (startReplay.factor startReplay fixed) motiveFixed
        obtain ⟨_, atFinish⟩ := StableOperand.motiveApplies trackedMotive.stable
          (StableType.equalityRight (StableOperand.type trackedProof.stable)) computed carrierFixed
          (finishReplay.factor finishReplay fixed) motiveFixed
        have oldMotive := motiveFormed.evaluates.reevaluates motiveRun capture.original
        have checkedBase := CheckedInCapture.checked capture fixed saved baseTyped baseKnown (fun sub =>
          (motiveFormed.stableOperand motiveKnown
            (StableType.equalityCarrier (proofTyped.stableTypeOfComparisons proofKnown)) sub).motiveFiber
            (((proofTyped.stableTypeOfComparisons proofKnown) sub).equalityOperands.1) oldStart)
          (oldStart.reevaluates atStart oldMotive startReplay) baseRun
        have trackedBase := checkedBase.track
          ((earlier (.single (.transportBase (proof := proofRun) (motive := motiveRun)
            (base := baseRun) (run := run)))).check checkedBase)
        cases outputReplay.deterministic (oldFinish.reevaluates atFinish oldMotive finishReplay)
        exact run.origin trackedProof trackedMotive atStart atFinish trackedBase output

end Tartlet.Proofs
