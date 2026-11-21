import Tartlet.Proofs.StableCapture

/-!
# Interpretation of validity evidence

Type formation supplies a model for the exact type obtained by
evaluation. For a type formed in a lexical telescope, interpret its
captured arguments and definitions before interpreting the formation.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics Tartlet.Implementation

private theorem _root_.Tartlet.Semantics.FormsType.stable {context : SemanticContext n}
    (formed : FormsType context expression term type level)
    (comparisons : LocalComparisons (.formation formed)) : StableType context type :=
  fun sub => (formed.relatedFormation comparisons sub).typeAt sub formed.evaluates

mutual
  theorem _root_.Tartlet.Semantics.ValidType.stable {context : SemanticContext n}
      (valid : ValidType context type)
      (comparisons : ∀ node, LocalComparisons node) : StableType context type :=
    match n, context, type, valid with
    | _, _, _, .formed formed => formed.stable (comparisons (.formation formed))
    | _, _, _, .instantiated wellFormed instantiated formed evaluated =>
      (instantiated.stableCapture wellFormed comparisons).formed formed (comparisons (.formation formed)) evaluated
    | _, _, _, .weakenBind _ prior => StableType.weakenAcross (fun sub => prior.stable comparisons sub) rfl rfl
    | _, _, _, .weakenDefine _ _ prior => StableType.weakenAcross (fun sub => prior.stable comparisons sub) rfl rfl
  termination_by structural valid

  theorem _root_.Tartlet.Semantics.Denotes.relatedOperand {context : SemanticContext n}
      {s t left right : Environment m n} (denotes : Denotes context type value)
      (comparisons : ∀ node, LocalComparisons node)
      (sub : RelatedSubstitution .standard context s t left right)
      (expected : RelatedTypeAt .standard s t type) : RelatedOperandAt s t type value :=
    match n, context, type, value, denotes with
    | _, _, _, _, .checked typing evaluated => by
      obtain ⟨_, _, leftEval, rightEval, member⟩ := typing.relatedEvaluation (comparisons (.check typing)) sub expected
      exact ⟨_, _, evaluated.reevaluates leftEval sub.leftReevaluation,
        evaluated.reevaluates rightEval sub.rightReevaluation, member⟩
    | _, _, _, _, .synthesized typing evaluated => by
      obtain ⟨_, _, leftEval, rightEval, member⟩ := typing.relatedEvaluation (comparisons (.synth typing)) sub
      exact ⟨_, _, evaluated.reevaluates leftEval sub.leftReevaluation,
        evaluated.reevaluates rightEval sub.rightReevaluation, member⟩
    | _, _, _, _, .instantiated wellFormed instantiated formed typing typeEval termEval =>
      let captured := instantiated.stableCapture wellFormed comparisons
      let computed := formed.evaluates.reevaluates typeEval captured.original
      captured.checked typing (comparisons (.check typing))
        (formed.stable (comparisons (.formation formed))) computed termEval sub
    | _, _, _, _, .weakenBind _ prior => by
      cases s <;> cases t <;> cases left <;> cases right
      exact (prior.relatedOperand comparisons (sub.beforeBind) expected.beforeExtension).underExtension _ _
    | _, _, _, _, .weakenDefine _ _ prior => by
      cases s <;> cases t <;> cases left <;> cases right
      exact (prior.relatedOperand comparisons (sub.beforeExtension rfl rfl) expected.beforeExtension).underExtension _ _
  termination_by structural denotes

  theorem _root_.Tartlet.Semantics.Instantiates.stableCapture
      {target : SemanticContext n} {env : Environment n slots} {source : SemanticContext slots}
      (captured : Instantiates target telescope env) (wellFormed : Context.WellFormed telescope source)
      (comparisons : ∀ node, LocalComparisons node) : StableCapture source target env :=
    match captured, wellFormed with
    | .empty, .empty => .empty
    | .bind prior domain argument, .bind priorWellFormed formed =>
      let earlier := prior.stableCapture priorWellFormed comparisons
      let stable : StableType _ _ := formed.stable (comparisons (.formation formed))
      let computed := formed.evaluates.reevaluates domain earlier.original
      let expected : StableType target _ := earlier.interpretType stable computed
      earlier.bind stable computed (fun sub => argument.relatedOperand comparisons sub (expected sub))
    | .define prior evaluated, .define priorWellFormed formed checked definition =>
      let earlier := prior.stableCapture priorWellFormed comparisons
      earlier.defineChecked checked (comparisons (.check checked))
        (formed.stable (comparisons (.formation formed))) definition evaluated
  termination_by structural captured
end

/-- If the conversions used in its declarations are stable, a well-formed
    context models its own types and values at the identity assignment. -/
theorem _root_.Tartlet.Semantics.SemanticContext.WellFormed.computation
    {context : SemanticContext n} (wf : context.WellFormed)
    (comparisons : ∀ node, LocalComparisons node) : ContextComputation context := by
  induction wf with
  | empty => exact ContextComputation.empty
  | bind _ valid computed =>
    have replay := valid.replaysType computed.leftReevaluation
    obtain ⟨_, _, _, _, left, right, model⟩ := valid.stable comparisons computed
    cases replay.deterministic left
    cases replay.deterministic right
    exact computed.bind valid model
  | defineChecked _ formation typing evaluated computed =>
    have type := formation.stable (comparisons (.formation formation)) computed
    exact computed.defineEvaluated evaluated (typing.relatedEvaluation (comparisons (.check typing)) computed type)
  | define _ typing evaluated computed =>
    exact computed.define typing evaluated (comparisons (.synth typing))

/-- Substitution stability of the typing comparisons yields normalization
    totality directly from the logical relation. -/
theorem normalizationTotal_of_localComparisons (comparisons : ∀ node, LocalComparisons node) :
    NormalizationTotal :=
  fun wf typing => (wf.computation comparisons).normalizes wf typing (comparisons (.synth typing))

end Tartlet.Proofs
