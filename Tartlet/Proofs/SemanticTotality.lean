import Tartlet.Proofs.Computability
import Tartlet.Proofs.ValidityInterpretation

/-!
# Total semantic operations from substitution-stable comparisons

The identity substitution places a well-formed context's original
values in the logical relation. Its reification and application
properties give the operations used by the checker, including when
the surrounding input will be rejected.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

private theorem ValidType.interpreted {context : SemanticContext n} {type : Value n}
    (valid : ValidType context type) (computed : ContextComputation context)
    (comparisons : ∀ node, LocalComparisons node) :
    ∃ (model : RelatedCandidate type type) (level : Nat), InterpretedAt .standard level model :=
  StableType.at_replay (fun sub => valid.stable comparisons sub) computed
    (valid.replaysType computed.leftReevaluation)

private theorem Denotes.memberInContext {context : SemanticContext n} {type value : Value n}
    {relation : RelatedCandidate type type}
    (denotes : Denotes context type value) (computed : ContextComputation context)
    (comparisons : ∀ node, LocalComparisons node)
    (typeReplay : Value.Reevaluates context.values type type)
    (model : InterpretedAt .standard level relation) : relation.holds id value value := by
  have expected : RelatedTypeAt .standard context.values context.values type :=
    ⟨_, _, relation, level, typeReplay, typeReplay, model⟩
  obtain ⟨_, _, left, right, member⟩ := denotes.relatedOperand comparisons computed expected
  have valueReplay := denotes.replaysValue computed.leftReevaluation
  cases valueReplay.deterministic left
  cases valueReplay.deterministic right
  exact member.member typeReplay typeReplay model

theorem typedComputability_of_localComparisons (comparisons : ∀ node, LocalComparisons node) :
    TypedComputability := by
  constructor
  · intro _ _ _ _ _ wf valid typed
    have computed := wf.computation comparisons
    rcases typed with checked | synthesized
    · obtain ⟨_, _, evaluated, _, _⟩ := checked.relatedEvaluation (comparisons (.check checked))
        computed (valid.stable comparisons computed)
      exact ⟨_, evaluated⟩
    · obtain ⟨_, _, evaluated, _, _⟩ := synthesized.relatedEvaluation (comparisons (.synth synthesized)) computed
      exact ⟨_, evaluated⟩
  · intro _ _ _ wf valid
    obtain ⟨model, _, _⟩ := ValidType.interpreted valid (wf.computation comparisons) comparisons
    obtain ⟨normal, _, read, _, _⟩ := model.typesAgree
    exact ⟨normal, read⟩
  · intro _ _ _ _ wf valid denotes
    have computed := wf.computation comparisons
    obtain ⟨model, _, interpreted⟩ := ValidType.interpreted valid computed comparisons
    have member := Denotes.memberInContext denotes computed comparisons
      (valid.replaysType computed.leftReevaluation) interpreted
    obtain ⟨normal, _, read, _, _⟩ := model.reifyAtIdentity member
    exact ⟨normal, read⟩
  · intro _ _ _ _ _ wf valid denotes
    have computed := wf.computation comparisons
    obtain ⟨_, _, model⟩ := ValidType.interpreted valid computed comparisons
    have replay := valid.replaysType computed.leftReevaluation
    cases replay with
    | pi domainReplay _ =>
      cases model with
      | pi domain _fibers =>
        rename_i family
        have member := Denotes.memberInContext denotes computed comparisons domainReplay domain
        have applied := family.leftApplies member
        rw [Closure.rename_id] at applied
        exact ⟨_, applied⟩
  · intro _ _ _ _ _ wf valid denotes
    have computed := wf.computation comparisons
    obtain ⟨_, _, model⟩ := ValidType.interpreted valid computed comparisons
    have replay := valid.replaysType computed.leftReevaluation
    cases replay with
    | sigma domainReplay _ =>
      cases model with
      | sigma domain _fibers =>
        rename_i family
        have member := Denotes.memberInContext denotes computed comparisons domainReplay domain
        have applied := family.leftApplies member
        rw [Closure.rename_id] at applied
        exact ⟨_, applied⟩
  · intro n context _ domain _ motive level _ wf valid family denotes
    have computed := wf.computation comparisons
    have replay := valid.replaysType computed.leftReevaluation
    obtain ⟨_, _, left, right, _, _, _, _, typeLeft, typeRight, model, member⟩ :=
      family.relatedEvaluation (comparisons (.motive family)) computed (valid.stable comparisons computed)
    cases family.evaluates.deterministic left
    cases family.evaluates.deterministic right
    have familyReplay : Value.Reevaluates context.values (.pi domain (.constant (.universe level)))
        (.pi domain (.constant (.universe level))) :=
      .pi replay (.syntax (.extend .empty .universe))
    cases familyReplay.deterministic typeLeft
    cases familyReplay.deterministic typeRight
    cases model with
    | pi domainModel _ =>
      have args := Denotes.memberInContext denotes computed comparisons replay domainModel
      obtain ⟨_, _, applied, _, _⟩ := member id args
      rw [Value.rename_id] at applied
      exact ⟨_, applied⟩

end Tartlet.Proofs
