import Tartlet.Proofs.TypingContextComparison

/-!
# Retargeting an elaborated term

Corresponding declarations may have different type codes. The
comparisons are stable under substitution, so typing can be replayed
with the same elaborated term and the same universe indices.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

private theorem TrackedContext.synthType {context : SemanticContext n} (tracked : TrackedContext context)
    (typed : Synthesizes context expression term type) : TrackedType context type :=
  ((TypingDerivation.synth typed).verified tracked).output

private theorem TrackedContext.formCode {context : SemanticContext n} (tracked : TrackedContext context)
    (formed : FormsType context expression term type level) : TrackedType context type :=
  ((TypingDerivation.formation formed).verified tracked).output.asType

private theorem TrackedOperand.firstExists {context : SemanticContext n} {p A : Value n}
    (pair : TrackedOperand context (.sigma A C) p) (computed : ContextComputation context) :
    ∃ value, ProjectsFirst p value := by
  obtain ⟨_, _, model, member⟩ := StableOperand.at_replay pair.stable computed pair.typeReplay pair.valueReplay
  cases model with
  | sigma _ _ =>
    obtain ⟨_, _, first, _, _, _, _, _, _, _⟩ := RelatedCandidate.sigma_project member
    exact ⟨_, first⟩

private theorem TypingContextComparison.motives {source target : SemanticContext n} {A B F G : Value n}
    (contexts : TypingContextComparison source target)
    (left : FormsFamily source expression A term F level) (right : FormsFamily target expression B term G level)
    (domain : TrackedType source A) (oldSupport : A.Supported source.Reflected)
    (revised : TrackedType target B) (newSupport : B.Supported target.Reflected)
    (types : DiagonalTypeComparison source target A B) :
    TrackedOperand source (.pi A (.constant (.universe level))) F ∧
    TrackedOperand target (.pi B (.constant (.universe level))) G ∧
    DiagonalMotiveComparison source target A B F G level := by
  have verified := (TypingDerivation.motive left).verified ⟨contexts.original, domain, oldSupport⟩
  have later := (TypingDerivation.motive right).verified ⟨contexts.revised, revised, newSupport⟩
  have original : TrackedOperand source (.pi A (.constant (.universe level))) F := verified.output
  refine ⟨original, later.output, DiagonalMotiveComparison.of_values
    (contexts.sameEvaluation original.stable (DiagonalTypeComparison.motiveType types level)
      left.evaluates right.evaluates ?_)⟩
  intro _ _ _ sub
  obtain ⟨_, _, evaluated, _, _⟩ := left.relatedEvaluation verified.comparisons sub (domain.stable sub)
  exact ⟨_, evaluated⟩

private theorem TypingContextComparison.motiveOpening {source target : SemanticContext n} {A B D U : Value n}
    (contexts : TypingContextComparison source target) (original : TrackedType source (.pi A C))
    (revised : TrackedType target (.pi B E)) (expected : TrackedType target D)
    (types : DiagonalTypeComparison source target (.pi A C) (.pi B E))
    (agrees : Conversion.TypesAgree B D)
    (oldOpening : AppliesClosure C.weaken U.freshNeutral (.universe level)) :
    AppliesClosure E.weaken D.freshNeutral (.universe level) := by
  obtain ⟨_, replay, _, _, model⟩ := contexts.modelAtTarget original.stable revised types
  obtain ⟨_, declared, _, _⟩ := revised.piParts
  have world := contexts.revised.computed
  obtain ⟨_, _, cast⟩ := TrackedType.compare world declared expected agrees world world declared.replay expected.replay
  obtain ⟨candidate, _, modelExpected⟩ := StableType.at_replay expected.stable world expected.replay
  have member : candidate.holds Fin.succ D.freshNeutral D.freshNeutral := by
    simpa only [Value.rename_id, Function.comp_id] using candidate.fresh (id : Renaming n n)
  cases replay with
  | pi _ closure =>
    cases model with
    | pi domain fibers =>
      rename_i family
      have args := (InterpretedAt.holds_iff_composable domain cast Fin.succ).mpr
        ((InterpretedAt.holds_iff_shared cast modelExpected (.inr rfl) Fin.succ).mpr member)
      have atLeft := family.leftApplies args
      have atRight := family.rightApplies args
      have isSort := RelatedMotive.universe_of_opened closure Fin.succ oldOpening atLeft
      have agreement := (family.fiber args).relation.typesAgree
      rw [isSort] at agreement
      have same := (RigidType.universe level).eq_of_agrees agreement
      rw [← same] at atRight
      exact atRight

mutual
  theorem _root_.Tartlet.Semantics.Synthesizes.retarget {source target : SemanticContext n}
      (typed : Synthesizes source expression term A) (contexts : TypingContextComparison source target) :
      ∃ B, Synthesizes target expression term B ∧ DiagonalTypeComparison source target A B :=
    match typed with
    | .var slot => ⟨_, .var slot, contexts.declarations slot⟩
    | .universe level => ⟨_, .universe level, DiagonalTypeComparison.identical (TrackedType.universe _).stable⟩
    | .nat => ⟨_, .nat, DiagonalTypeComparison.identical (TrackedType.universe 0).stable⟩
    | .atom => ⟨_, .atom, DiagonalTypeComparison.identical (TrackedType.universe 0).stable⟩
    | .trivial => ⟨_, .trivial, DiagonalTypeComparison.identical (TrackedType.universe 0).stable⟩
    | .absurd => ⟨_, .absurd, DiagonalTypeComparison.identical (TrackedType.universe 0).stable⟩
    | .ann annotation body => by
      obtain ⟨_, formed, types⟩ := annotation.retarget contexts
      have expected := contexts.original.formCode annotation
      have revised := contexts.revised.formCode formed
      exact ⟨_, .ann formed (body.retarget contexts expected (annotation.evaluates.supported contexts.original.valueSupport)
        revised (formed.evaluates.supported contexts.revised.valueSupport) types), types⟩
    | .pi domain body => by
      obtain ⟨_, formed, types⟩ := domain.retarget contexts
      let extended := contexts.bind (contexts.original.formCode domain) (domain.evaluates.supported contexts.original.valueSupport)
        (contexts.revised.formCode formed) (formed.evaluates.supported contexts.revised.valueSupport) types
      obtain ⟨_, formedBody, _⟩ := body.retarget extended
      exact ⟨_, .pi formed formedBody, DiagonalTypeComparison.identical (TrackedType.universe _).stable⟩
    | .sigma domain body => by
      obtain ⟨_, formed, types⟩ := domain.retarget contexts
      let extended := contexts.bind (contexts.original.formCode domain) (domain.evaluates.supported contexts.original.valueSupport)
        (contexts.revised.formCode formed) (formed.evaluates.supported contexts.revised.valueSupport) types
      obtain ⟨_, formedBody, _⟩ := body.retarget extended
      exact ⟨_, .sigma formed formedBody, DiagonalTypeComparison.identical (TrackedType.universe _).stable⟩
    | .app fn arg evaluated applied => by
      obtain ⟨_, checkedFn, types⟩ := fn.retarget contexts
      have sourceType := contexts.original.synthType fn
      have targetType := contexts.revised.synthType checkedFn
      obtain ⟨_, _, rfl⟩ := contexts.piShape sourceType targetType types
      obtain ⟨_, sourceDomain, _, _⟩ := sourceType.piParts
      obtain ⟨_, targetDomain, _, _⟩ := targetType.piParts
      have supportL := (fn.supportedType contexts.original.typeSupport contexts.original.valueSupport).1
      have supportR := (checkedFn.supportedType contexts.revised.typeSupport contexts.revised.valueSupport).1
      have domains : DiagonalTypeComparison source target _ _ :=
        DiagonalTypeComparison.piDomain sourceType.stable targetType.stable types
      have checkedArg := arg.retarget contexts sourceDomain supportL targetDomain supportR domains
      obtain ⟨_, run, operand⟩ := contexts.revised.evalCheck targetDomain supportR checkedArg
      obtain ⟨original, args⟩ := contexts.checkedValues sourceDomain supportL arg domains evaluated run
      obtain ⟨_, opened⟩ := targetType.applyPi operand contexts.revised.computed
      exact ⟨_, .app checkedFn checkedArg run opened,
        DiagonalTypeComparison.piFibers sourceType.stable targetType.stable types
          original.stable operand.stable args applied opened⟩
    | .car pair => by
      obtain ⟨_, typed, types⟩ := pair.retarget contexts
      have sourceType := contexts.original.synthType pair
      have targetType := contexts.revised.synthType typed
      obtain ⟨_, _, rfl⟩ := contexts.sigmaShape sourceType targetType types
      exact ⟨_, .car typed, DiagonalTypeComparison.sigmaDomain sourceType.stable targetType.stable types⟩
    | .cdr pair evaluated first applied => by
      obtain ⟨_, typed, types⟩ := pair.retarget contexts
      have sourceType := contexts.original.synthType pair
      have targetType := contexts.revised.synthType typed
      obtain ⟨_, _, rfl⟩ := contexts.sigmaShape sourceType targetType types
      obtain ⟨_, run, targetPair⟩ := contexts.revised.evalSynth typed
      obtain ⟨sourcePair, pairs⟩ := contexts.synthesizedValues pair types evaluated run
      obtain ⟨_, projected⟩ := targetPair.firstExists contexts.revised.computed
      have head := targetPair.projectFirst projected
      have original := sourcePair.projectFirst first
      obtain ⟨_, opened⟩ := targetType.applySigma head contexts.revised.computed
      exact ⟨_, .cdr typed run projected opened, DiagonalTypeComparison.sigmaFiber sourceType.stable targetType.stable
        types original.stable head.stable (DiagonalValueComparison.car sourcePair.stable targetPair.stable pairs first projected)
        applied opened⟩
    | .eq type first last => by
      obtain ⟨_, formed, types⟩ := type.retarget contexts
      have expected := contexts.original.formCode type
      have revised := contexts.revised.formCode formed
      have supportL := type.evaluates.supported contexts.original.valueSupport
      have supportR := formed.evaluates.supported contexts.revised.valueSupport
      exact ⟨_, .eq formed (first.retarget contexts expected supportL revised supportR types)
        (last.retarget contexts expected supportL revised supportR types),
        DiagonalTypeComparison.identical (TrackedType.universe _).stable⟩
    | .indAbsurd proof type => by
      obtain ⟨_, formed, types⟩ := type.retarget contexts
      exact ⟨_, .indAbsurd (proof.retarget contexts TrackedType.absurd trivial TrackedType.absurd trivial
        (DiagonalTypeComparison.identical (TrackedType.absurd (context := source)).stable)) formed, types⟩
    | .indNat targetTerm family atZero base step evaluated atTarget => by
      have domains : DiagonalTypeComparison source target .nat .nat :=
        DiagonalTypeComparison.identical (TrackedType.nat (context := source)).stable
      obtain ⟨_, formed⟩ := family.retarget contexts TrackedType.nat trivial TrackedType.nat trivial domains
      obtain ⟨sourceMotive, revisedMotive, motives⟩ := contexts.motives family formed TrackedType.nat trivial TrackedType.nat trivial domains
      have checked := targetTerm.retarget contexts TrackedType.nat trivial TrackedType.nat trivial domains
      obtain ⟨_, run, number⟩ := contexts.revised.evalCheck TrackedType.nat trivial checked
      obtain ⟨original, numbers⟩ := contexts.checkedValues TrackedType.nat trivial targetTerm domains evaluated run
      obtain ⟨_, zero⟩ := revisedMotive.motiveApplies TrackedOperand.zero contexts.revised.computed
      obtain ⟨_, applied⟩ := revisedMotive.motiveApplies number contexts.revised.computed
      have sourceBase := (sourceMotive.applyAsMotive TrackedOperand.zero contexts.original.computed atZero).asType
      have targetBase := (revisedMotive.applyAsMotive TrackedOperand.zero contexts.revised.computed zero).asType
      have supportL := family.supportedValue contexts.original.valueSupport
      have supportR := formed.supportedValue contexts.revised.valueSupport
      have checkedBase := base.retarget contexts sourceBase (atZero.supported supportL trivial)
        targetBase (zero.supported supportR trivial)
        (DiagonalMotiveComparison.fiber StableOperand.zero StableOperand.zero sourceMotive.stable revisedMotive.stable
          DiagonalValueComparison.zero motives atZero zero)
      have checkedStep := step.retarget contexts sourceMotive.inductionStepType ⟨trivial, trivial, supportL⟩
        revisedMotive.inductionStepType ⟨trivial, trivial, supportR⟩
        (DiagonalMotiveComparison.stepType sourceMotive.stable revisedMotive.stable motives)
      exact ⟨_, .indNat checked formed zero checkedBase checkedStep run applied,
        DiagonalMotiveComparison.fiber original.stable number.stable sourceMotive.stable revisedMotive.stable
          numbers motives atTarget applied⟩
    | .replace proof family atLeft base atRight => by
      obtain ⟨_, typed, types⟩ := proof.retarget contexts
      have sourceType := contexts.original.synthType proof
      have targetType := contexts.revised.synthType typed
      obtain ⟨_, _, _, rfl⟩ := contexts.eqShape sourceType targetType types
      obtain ⟨sourceCarrier, sourceLeft, sourceRight⟩ := sourceType.equalityParts
      obtain ⟨targetCarrier, targetLeft, targetRight⟩ := targetType.equalityParts
      have supportL := proof.supportedType contexts.original.typeSupport contexts.original.valueSupport
      have supportR := typed.supportedType contexts.revised.typeSupport contexts.revised.valueSupport
      have carriers : DiagonalTypeComparison source target _ _ :=
        DiagonalTypeComparison.equalityCarrier sourceType.stable targetType.stable types
      obtain ⟨_, formed⟩ := family.retarget contexts sourceCarrier supportL.1 targetCarrier supportR.1 carriers
      obtain ⟨sourceMotive, targetMotive, motives⟩ :=
        contexts.motives family formed sourceCarrier supportL.1 targetCarrier supportR.1 carriers
      obtain ⟨_, openedLeft⟩ := targetMotive.motiveApplies targetLeft contexts.revised.computed
      obtain ⟨_, openedRight⟩ := targetMotive.motiveApplies targetRight contexts.revised.computed
      have sourceBase := (sourceMotive.applyAsMotive sourceLeft contexts.original.computed atLeft).asType
      have targetBase := (targetMotive.applyAsMotive targetLeft contexts.revised.computed openedLeft).asType
      have checked := base.retarget contexts sourceBase
        (atLeft.supported (family.supportedValue contexts.original.valueSupport) supportL.2.1) targetBase
        (openedLeft.supported (formed.supportedValue contexts.revised.valueSupport) supportR.2.1)
        (DiagonalMotiveComparison.fiber sourceLeft.stable targetLeft.stable sourceMotive.stable targetMotive.stable
          (DiagonalTypeComparison.equalityLeft sourceType.stable targetType.stable types) motives atLeft openedLeft)
      exact ⟨_, .replace typed formed openedLeft checked openedRight,
        DiagonalMotiveComparison.fiber sourceRight.stable targetRight.stable sourceMotive.stable targetMotive.stable
          (DiagonalTypeComparison.equalityRight sourceType.stable targetType.stable types) motives atRight openedRight⟩
  termination_by structural typed

  theorem _root_.Tartlet.Semantics.Checks.retarget {source target : SemanticContext n}
      {A B : Value n} (typed : Checks source expression A term) (contexts : TypingContextComparison source target)
      (expected : TrackedType source A) (support : A.Supported source.Reflected)
      (revised : TrackedType target B) (newSupport : B.Supported target.Reflected)
      (types : DiagonalTypeComparison source target A B) : Checks target expression B term :=
    match typed with
    | .conv inferred agreement => by
      obtain ⟨_, synthesized, comparable⟩ := inferred.retarget contexts
      have original := contexts.original.synthType inferred
      have targetType := contexts.revised.synthType synthesized
      exact .conv synthesized (contexts.cast original.stable expected.stable targetType revised comparable types
        (TrackedType.compare contexts.original.computed original expected agreement))
    | .lam opened body => by
      obtain ⟨_, _, rfl⟩ := contexts.piShape expected revised types
      obtain ⟨_, domain, _, _⟩ := expected.piParts
      obtain ⟨_, newDomain, _, _⟩ := revised.piParts
      obtain ⟨_, originalBody, originalSupport⟩ := contexts.original.openPiInput expected support opened
      obtain ⟨_, openRight, _, revisedBody, innerSupport⟩ := contexts.revised.openPiAtFresh revised newSupport
      have inner := contexts.bind domain support.1 newDomain newSupport.1
        (DiagonalTypeComparison.piDomain expected.stable revised.stable types)
      exact .lam openRight (body.retarget inner originalBody originalSupport revisedBody innerSupport
        (DiagonalTypeComparison.openPi expected.stable revised.stable types opened openRight))
    | .cons first evaluated opened last => by
      obtain ⟨_, _, rfl⟩ := contexts.sigmaShape expected revised types
      obtain ⟨_, domain, familyL, replayL⟩ := expected.sigmaParts
      obtain ⟨_, newDomain, familyR, replayR⟩ := revised.sigmaParts
      have domains : DiagonalTypeComparison source target _ _ :=
        DiagonalTypeComparison.sigmaDomain expected.stable revised.stable types
      have checked := first.retarget contexts domain support.1 newDomain newSupport.1 domains
      obtain ⟨_, run, operand⟩ := contexts.revised.evalCheck newDomain newSupport.1 checked
      obtain ⟨original, arguments⟩ := contexts.checkedValues domain support.1 first domains evaluated run
      obtain ⟨_, applied⟩ := revised.applySigma operand contexts.revised.computed
      have leftType := familyL.apply replayL original contexts.original.computed opened
      have rightType := familyR.apply replayR operand contexts.revised.computed applied
      exact .cons checked run applied (last.retarget contexts leftType
        (opened.supported support.2 (evaluated.supported contexts.original.valueSupport)) rightType
        (applied.supported newSupport.2 (run.supported contexts.revised.valueSupport))
        (DiagonalTypeComparison.sigmaFiber expected.stable revised.stable types original.stable operand.stable
          arguments opened applied))
    | .zero => by cases contexts.rigid .nat expected revised types; exact .zero
    | .add1 predecessor => by
      cases contexts.rigid .nat expected revised types
      exact .add1 (predecessor.retarget contexts expected support revised newSupport types)
    | .sole => by cases contexts.rigid .trivial expected revised types; exact .sole
    | .quote symbol => by cases contexts.rigid .atom expected revised types; exact .quote symbol
    | .same agreement => by
      obtain ⟨_, _, _, rfl⟩ := contexts.eqShape expected revised types
      have original := (TypingDerivation.check (.same agreement)).verified ⟨contexts.original, expected, support⟩
      have member := contexts.original.trackCheck (.same agreement) original.comparisons expected .same
      exact .same (contexts.sameEndpoints member.stable revised types)
  termination_by structural typed

  theorem _root_.Tartlet.Semantics.FormsType.retarget {source target : SemanticContext n}
      (formed : FormsType source expression term A level) (contexts : TypingContextComparison source target) :
      ∃ B, FormsType target expression term B level ∧ DiagonalTypeComparison source target A B :=
    match formed with
    | .type typed evaluated => by
      obtain ⟨_, synthesized, types⟩ := typed.retarget contexts
      cases contexts.rigid (.universe level) (TrackedType.universe level) (contexts.revised.synthType synthesized) types
      obtain ⟨_, run, _⟩ := contexts.revised.evalSynth synthesized
      exact ⟨_, .type synthesized run, DiagonalValueComparison.codes
        (contexts.synthesizedValues typed types evaluated run).2⟩
  termination_by structural formed

  theorem _root_.Tartlet.Semantics.FormsFamily.retarget {source target : SemanticContext n}
      {A B : Value n} (formed : FormsFamily source expression A term F level)
      (contexts : TypingContextComparison source target) (domain : TrackedType source A)
      (support : A.Supported source.Reflected) (revised : TrackedType target B) (newSupport : B.Supported target.Reflected)
      (types : DiagonalTypeComparison source target A B) :
      ∃ G, FormsFamily target expression B term G level :=
    match formed with
    | .lam body => by
      obtain ⟨_, revisedBody, _⟩ := body.retarget (contexts.bind domain support revised newSupport types)
      exact ⟨_, .lam revisedBody⟩
    | .synth typed agreement opened _ => by
      obtain ⟨_, synthesized, comparable⟩ := typed.retarget contexts
      have function := contexts.original.synthType typed
      have moved := contexts.revised.synthType synthesized
      obtain ⟨_, _, rfl⟩ := contexts.piShape function moved comparable
      obtain ⟨_, originalDomain, _, _⟩ := function.piParts
      obtain ⟨_, targetDomain, _, _⟩ := moved.piParts
      have domains : DiagonalTypeComparison source target _ _ :=
        DiagonalTypeComparison.piDomain function.stable moved.stable comparable
      have agrees := contexts.cast originalDomain.stable domain.stable targetDomain revised domains types
        (TrackedType.compare contexts.original.computed originalDomain domain agreement)
      have opening := contexts.motiveOpening function moved revised comparable agrees opened
      obtain ⟨_, evaluated, _⟩ := contexts.revised.evalSynth synthesized
      exact ⟨_, .synth synthesized agrees opening evaluated⟩
  termination_by structural formed
end

end Tartlet.Proofs
