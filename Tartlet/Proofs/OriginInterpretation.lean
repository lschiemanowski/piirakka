import Tartlet.Proofs.TypeOrigins

/-!
# Interpreting type origins

A substitution interprets the type and elaboration at each recorded
origin. The computations in the origin identify the exact result types
and operands, including those obtained by opening captured closures.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

/-- Both substitutions replay the same source operand, and the results
    are related at the replayed carrier. -/
def RelatedOperandAt (s t : Environment m n) (A a : Value n) : Prop :=
  ∃ left right, Value.Reevaluates s a left ∧ Value.Reevaluates t a right ∧
    RelatedValueAt .standard s t A left right

theorem RelatedOperandAt.underExtension {s t : Environment m n} {A a : Value n}
    (related : RelatedOperandAt s t A a) (leftArgument rightArgument : Value m) :
    RelatedOperandAt (s.extend leftArgument) (t.extend rightArgument) A.weaken a.weaken := by
  obtain ⟨_, _, left, right, members⟩ := related
  exact ⟨_, _, left.underExtension leftArgument, right.underExtension rightArgument,
    members.underExtension leftArgument rightArgument⟩

theorem RelatedTypeAt.piDomain {s t : Environment m n} {A : Value n}
    (type : RelatedTypeAt .standard s t (.pi A C)) : RelatedTypeAt .standard s t A := by
  obtain ⟨_, _, _, _, left, right, interpreted⟩ := type
  cases left with
  | pi leftDomain _ =>
    cases right with
    | pi rightDomain _ =>
      cases interpreted with
      | pi model _ => exact ⟨_, _, _, _, leftDomain, rightDomain, model⟩

theorem RelatedTypeAt.sigmaDomain {s t : Environment m n} {A : Value n}
    (type : RelatedTypeAt .standard s t (.sigma A C)) : RelatedTypeAt .standard s t A := by
  obtain ⟨_, _, _, _, left, right, interpreted⟩ := type
  cases left with
  | sigma leftDomain _ =>
    cases right with
    | sigma rightDomain _ =>
      cases interpreted with
      | sigma model _ => exact ⟨_, _, _, _, leftDomain, rightDomain, model⟩

theorem RelatedTypeAt.equalityOperands {s t : Environment m n} {A a b : Value n}
    (type : RelatedTypeAt .standard s t (.eq A a b)) :
    RelatedOperandAt s t A a ∧ RelatedOperandAt s t A b := by
  obtain ⟨_, _, _, _, left, right, interpreted⟩ := type
  cases left with
  | eq leftCarrier leftStart leftEnd =>
    cases right with
    | eq rightCarrier rightStart rightEnd =>
      cases interpreted with
      | eq model initial final =>
        exact ⟨⟨_, _, leftStart, rightStart, _, _, _, _, leftCarrier, rightCarrier, model, initial⟩,
          ⟨_, _, leftEnd, rightEnd, _, _, _, _, leftCarrier, rightCarrier, model, final⟩⟩

theorem RelatedTypeAt.piFiber {s t : Environment m n} {A a B : Value n}
    (type : RelatedTypeAt .standard s t (.pi A C))
    (argument : RelatedOperandAt s t A a) (applied : AppliesClosure C a B) :
    RelatedTypeAt .standard s t B := by
  obtain ⟨_, _, _, _, left, right, interpreted⟩ := type
  obtain ⟨_, _, leftArg, rightArg, arguments⟩ := argument
  cases left with
  | pi leftDomain leftClosure =>
    cases right with
    | pi rightDomain rightClosure =>
      cases interpreted with
      | pi domain fibers =>
        rename_i family
        have args := arguments.member leftDomain rightDomain domain
        have leftApplied := family.leftApplies args
        have rightApplied := family.rightApplies args
        rw [Closure.rename_id] at leftApplied rightApplied
        exact ⟨_, _, _, _, applied.reevaluates leftApplied (.lam leftClosure) leftArg,
          applied.reevaluates rightApplied (.lam rightClosure) rightArg, fibers args⟩

theorem RelatedTypeAt.sigmaFiber {s t : Environment m n} {A a B : Value n}
    (type : RelatedTypeAt .standard s t (.sigma A C))
    (argument : RelatedOperandAt s t A a) (applied : AppliesClosure C a B) :
    RelatedTypeAt .standard s t B := by
  obtain ⟨_, _, _, _, left, right, interpreted⟩ := type
  obtain ⟨_, _, leftArg, rightArg, arguments⟩ := argument
  cases left with
  | sigma leftDomain leftClosure =>
    cases right with
    | sigma rightDomain rightClosure =>
      cases interpreted with
      | sigma domain fibers =>
        rename_i family
        have args := arguments.member leftDomain rightDomain domain
        have leftApplied := family.leftApplies args
        have rightApplied := family.rightApplies args
        rw [Closure.rename_id] at leftApplied rightApplied
        exact ⟨_, _, _, _, applied.reevaluates leftApplied (.lam leftClosure) leftArg,
          applied.reevaluates rightApplied (.lam rightClosure) rightArg, fibers args⟩

theorem RelatedTypeAt.openedPiFiber {s t : Environment m n} {A : Value n}
    (type : RelatedTypeAt .standard s t (.pi A C))
    (argument : RelatedValueAt .standard s t A a b) (opened : AppliesClosure C.weaken A.freshNeutral B) :
    RelatedTypeAt .standard (s.extend a) (t.extend b) B := by
  obtain ⟨_, _, _, _, left, right, interpreted⟩ := type
  cases left with
  | pi leftDomain leftClosure =>
    cases right with
    | pi rightDomain rightClosure =>
      cases interpreted with
      | pi domain fibers =>
        rename_i family
        have args := argument.member leftDomain rightDomain domain
        have leftApplied := family.leftApplies args
        have rightApplied := family.rightApplies args
        rw [Closure.rename_id] at leftApplied rightApplied
        exact ⟨_, _, _, _, opened.reevaluates leftApplied (.lam (leftClosure.underExtension a)) (.neutral (.var 0)),
          opened.reevaluates rightApplied (.lam (rightClosure.underExtension b)) (.neutral (.var 0)), fibers args⟩

theorem RelatedOperandAt.first {s t : Environment m n} {A p a : Value n}
    (pair : RelatedOperandAt s t (.sigma A C) p) (projection : ProjectsFirst p a) :
    RelatedOperandAt s t A a := by
  obtain ⟨_, _, leftPair, rightPair, _, _, _, _, left, right, interpreted, members⟩ := pair
  cases left with
  | sigma leftDomain _ =>
    cases right with
    | sigma rightDomain _ =>
      cases interpreted with
      | sigma domain _ =>
        obtain ⟨_, _, leftFirst, rightFirst, firsts, _, _, _, _, _⟩ := RelatedCandidate.sigma_project members
        exact ⟨_, _, projection.reevaluates leftFirst leftPair, projection.reevaluates rightFirst rightPair,
          _, _, _, _, leftDomain, rightDomain, domain, firsts⟩

theorem RelatedOperandAt.motiveFiber {s t : Environment m n} {A F a B : Value n}
    (motive : RelatedOperandAt s t (.pi A (.constant (.universe level))) F)
    (argument : RelatedOperandAt s t A a) (applied : Applies F a B) :
    RelatedTypeAt .standard s t B := by
  obtain ⟨leftMotive, rightMotive, leftRun, rightRun, motives⟩ := motive
  obtain ⟨_, _, leftArg, rightArg, _, _, domain, domainLevel, leftDomain, rightDomain, domainModel, args⟩ :=
    argument
  have model : InterpretedAt .standard (max domainLevel (level + 1))
      (domain.pi (motiveCodomains .standard level domain)) :=
    .pi (InterpretedAt.raise domainModel (Nat.le_max_left _ _))
      (fun _ => .sort (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)))
  have related : RelatedMotive .standard domain level leftMotive rightMotive :=
    motives.member (.pi leftDomain (.syntax (.extend .empty .universe)))
      (.pi rightDomain (.syntax (.extend .empty .universe))) model
  have leftApplied := related.leftApplies id args
  have rightApplied := related.rightApplies id args
  rw [Value.rename_id] at leftApplied rightApplied
  exact ⟨_, _, _, _, applied.reevaluates leftApplied leftRun leftArg,
    applied.reevaluates rightApplied rightRun rightArg, related.fiberInterpreted id args⟩

theorem RelatedOperandAt.inductionStep {s t : Environment m n} {F : Value n}
    (motive : RelatedOperandAt s t (.pi .nat (.constant (.universe level))) F) :
    RelatedTypeAt .standard s t (indNatStepType F) := by
  obtain ⟨leftMotive, rightMotive, leftRun, rightRun, motives⟩ := motive
  have model : InterpretedAt .standard (level + 1)
      ((RelatedCandidate.nat (n := m)).pi (motiveCodomains .standard level RelatedCandidate.nat)) :=
    .pi .nat (fun _ => .sort (Nat.lt_succ_self _))
  have related : RelatedMotive .standard RelatedCandidate.nat level leftMotive rightMotive :=
    motives.member (.pi .nat (.syntax (.extend .empty .universe)))
      (.pi .nat (.syntax (.extend .empty .universe))) model
  exact ⟨_, _, _, _, RelatedMotive.stepTypeReplay leftRun, RelatedMotive.stepTypeReplay rightRun,
    related.inductionStep⟩

mutual
  /-- Interpret a type from the premises that supplied it. Every typing
      derivation named by the origin comes with its own comparisons. -/
  theorem TypeOrigin.related {context : SemanticContext n}
      (origin : TypeOrigin available context type)
      (comparisons : ∀ {node}, available node → LocalComparisons node)
      {s t env env' : Environment m n}
      (substitution : RelatedSubstitution .standard context s t env env') :
      RelatedTypeAt .standard s t type :=
    match n, context, type, origin with
    | _, _, _, .declaration slot => (substitution.lookup slot).type
    | _, _, _, .formed typing known =>
      (typing.relatedFormation (comparisons known) substitution).typeAt substitution typing.evaluates
    | _, _, _, .universe level =>
      ⟨_, _, (universeCodeAt .standard level).relation, level + 1, .universe, .universe, .sort (Nat.lt_succ_self _)⟩
    | _, _, _, .nat => .nat
    | _, _, _, .absurd => .absurd
    | _, _, _, .piDomain type => (type.related comparisons substitution).piDomain
    | _, _, _, .sigmaDomain type => (type.related comparisons substitution).sigmaDomain
    | _, _, _, .piFiber type arg applied =>
      (type.related comparisons substitution).piFiber (arg.related comparisons substitution) applied
    | _, _, _, .sigmaFiber type arg applied =>
      (type.related comparisons substitution).sigmaFiber (arg.related comparisons substitution) applied
    | _, _, _, .openedPiFiber type opened => by
      cases s with
      | extend =>
        cases t with
        | extend =>
          cases env with
          | extend =>
            cases env' with
            | extend =>
              exact (type.related comparisons substitution.beforeBind).openedPiFiber substitution.bindArgument opened
    | _, _, _, .equalityCarrier type => by
      obtain ⟨⟨_, _, _, _, operand⟩, _⟩ := (type.related comparisons substitution).equalityOperands
      exact operand.type
    | _, _, _, .motiveFiber motive argument applied =>
      (motive.related comparisons substitution).motiveFiber (argument.related comparisons substitution) applied
    | _, _, _, .inductionStep motive => (motive.related comparisons substitution).inductionStep
  termination_by structural origin

  theorem OperandOrigin.related {context : SemanticContext n}
      (origin : OperandOrigin available context type value)
      (comparisons : ∀ {node}, available node → LocalComparisons node)
      {s t env env' : Environment m n}
      (substitution : RelatedSubstitution .standard context s t env env') :
      RelatedOperandAt s t type value :=
    match origin with
    | .checked type typing run known => by
      obtain ⟨_, _, left, right, members⟩ :=
        typing.relatedEvaluation (comparisons known) substitution (type.related comparisons substitution)
      exact ⟨_, _, run.reevaluates left substitution.leftReevaluation,
        run.reevaluates right substitution.rightReevaluation, members⟩
    | .synthesized _ typing run known => by
      obtain ⟨_, _, left, right, members⟩ := typing.relatedEvaluation (comparisons known) substitution
      exact ⟨_, _, run.reevaluates left substitution.leftReevaluation,
        run.reevaluates right substitution.rightReevaluation, members⟩
    | .first _ pair projection => (pair.related comparisons substitution).first projection
    | .equalityLeft type => (type.related comparisons substitution).equalityOperands.1
    | .equalityRight type => (type.related comparisons substitution).equalityOperands.2
    | .zero => ⟨_, _, .zero, .zero, _, _, RelatedCandidate.nat, 0, .nat, .nat, .nat, .zero⟩
  termination_by structural origin

  theorem MotiveOrigin.related {context : SemanticContext n}
      (origin : MotiveOrigin available context domain term value level)
      (comparisons : ∀ {node}, available node → LocalComparisons node)
      {s t env env' : Environment m n}
      (substitution : RelatedSubstitution .standard context s t env env') :
      RelatedOperandAt s t (.pi domain (.constant (.universe level))) value :=
    match origin with
    | .formed domain typing known => by
      obtain ⟨_, _, left, right, members⟩ :=
        typing.relatedEvaluation (comparisons known) substitution (domain.related comparisons substitution)
      exact ⟨_, _, typing.evaluates.reevaluates left substitution.leftReevaluation,
        typing.evaluates.reevaluates right substitution.rightReevaluation, members⟩
  termination_by structural origin
end

end Tartlet.Proofs
