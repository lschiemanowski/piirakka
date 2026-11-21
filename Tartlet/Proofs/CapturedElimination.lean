import Tartlet.Proofs.CapturedBinders

/-!
# Types of eliminators in their captured slots

The type computed by the lexical typing judgment is replayed at the
actual operands. The representative of a capture supplies termination
and a type interpretation. Correspondence transfers the computations
to the actual slots and identifies their exact results.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

theorem ReindexedSlots.symmAtId {env revised : Environment n slots}
    (layouts : ReindexedSlots env revised id id) : ReindexedSlots revised env id id :=
  fun slot => (layouts slot).symm

theorem _root_.Tartlet.Semantics.Evaluates.correspondsAtId {env revised : Environment n slots}
    (run : Evaluates env term value) (revisedRun : Evaluates revised term other)
    (layouts : ReindexedSlots env revised id id) : ReindexedValue n value other := by
  obtain ⟨_, evaluated, layout⟩ := run.reindexLexical layouts (Syntax.rename_id term).symm
  rw [Syntax.rename_id] at evaluated
  cases revisedRun.deterministic evaluated
  exact layout

theorem _root_.Tartlet.Semantics.ProjectsSecond.firstExists {p b : Value n}
    (second : ProjectsSecond p b) : ∃ a, ProjectsFirst p a := by
  cases second with
  | pair => exact ⟨_, .pair⟩
  | neutral => exact ⟨_, .neutral⟩

theorem _root_.Tartlet.Semantics.Conversion.TypesAgree.piDomains {A B : Value n} {C D : Closure n}
    (agrees : Conversion.TypesAgree (.pi A C) (.pi B D)) : Conversion.TypesAgree A B := by
  obtain ⟨_, _, first, second, same⟩ := agrees
  cases first with
  | pi left _ _ =>
    cases second with
    | pi right _ _ => exact ⟨_, _, left, right, same.1⟩

/-- The type of an application replays to the result of applying the
    replayed function codomain to the argument actually passed. -/
theorem _root_.Tartlet.Semantics.Instantiates.applicationTypes {context : SemanticContext n}
    {lexical : SemanticContext slots} {env : Environment n slots} {domain : Value slots} {a : Value n}
    (captured : Instantiates context telescope env) (wellFormed : Context.WellFormed telescope lexical)
    (ambient : context.WellFormed)
    (fn : Synthesizes lexical function fnTerm (.pi domain codomain))
    (argument : Checks lexical input domain argTerm)
    (lexicalArg : Evaluates lexical.values argTerm original)
    (lexicalFiber : AppliesClosure codomain original result)
    (rawArg : Evaluates env argTerm a) :
    ∃ A C B, Value.Reevaluates env domain A ∧ Closure.Reevaluates env codomain C ∧
      AppliesClosure C a B ∧ Value.Reevaluates env result B := by
  obtain ⟨_, layouts, assigned⟩ := captured.relatedSlots wellFormed ambient
  have tracked := wellFormed.tracked
  have functionType := ((TypingDerivation.synth fn).verified tracked).output
  have support := (fn.supportedType tracked.typeSupport tracked.valueSupport).1
  obtain ⟨_, domainType, _, _⟩ := functionType.piParts
  have known := ((TypingDerivation.check argument).verified ⟨tracked, domainType, support⟩).comparisons
  obtain ⟨_, _, _, level, lhs, rhs, model⟩ := functionType.stable assigned
  cases lhs.deterministic rhs
  cases lhs with
  | pi representedDomain representedClosure =>
    cases model with
    | pi domainModel fibers =>
      rename_i family
      obtain ⟨_, _, argRun, _, args⟩ := argument.relatedEvaluation known assigned
        ⟨_, _, _, level, representedDomain, representedDomain, domainModel⟩
      have operands := args.member representedDomain representedDomain domainModel
      have opened := family.leftApplies operands
      rw [Closure.rename_id] at opened
      obtain ⟨_, rawDomain, _⟩ := representedDomain.inCorrespondingSlots layouts.symmAtId
      obtain ⟨_, rawClosure, closures⟩ := representedClosure.inCorrespondingSlots layouts.symmAtId
      obtain ⟨_, applied, _⟩ := opened.reindexLexical closures (rawArg.correspondsAtId argRun layouts).symm
      exact ⟨_, _, _, rawDomain, rawClosure, applied,
        lexicalFiber.reevaluates applied (.lam rawClosure)
          (lexicalArg.reevaluates rawArg (captured.realizesValues wellFormed))⟩

/-- The dependent second projection uses the first projection of the
    actual pair. Replaying the lexical result type yields that fiber. -/
theorem _root_.Tartlet.Semantics.Instantiates.secondProjectionTypes {context : SemanticContext n}
    {lexical : SemanticContext slots} {env : Environment n slots} {domain : Value slots} {p a : Value n}
    (captured : Instantiates context telescope env) (wellFormed : Context.WellFormed telescope lexical)
    (ambient : context.WellFormed)
    (pair : Synthesizes lexical expression pairTerm (.sigma domain codomain))
    (lexicalPair : Evaluates lexical.values pairTerm original)
    (lexicalFirst : ProjectsFirst original first) (lexicalFiber : AppliesClosure codomain first result)
    (rawPair : Evaluates env pairTerm p) (rawFirst : ProjectsFirst p a) :
    ∃ A C B, Value.Reevaluates env domain A ∧ Closure.Reevaluates env codomain C ∧
      AppliesClosure C a B ∧ Value.Reevaluates env result B := by
  obtain ⟨_, layouts, assigned⟩ := captured.relatedSlots wellFormed ambient
  have known := (TypingDerivation.synth pair).verified wellFormed.tracked
  obtain ⟨_, _, pairRun, _, _, _, _, _, lhs, rhs, model, member⟩ :=
    pair.relatedEvaluation known.comparisons assigned
  cases lhs.deterministic rhs
  cases lhs with
  | sigma representedDomain representedClosure =>
    cases model with
    | sigma domainModel fibers =>
      rename_i family
      obtain ⟨_, _, projected, _, firsts, _, _, _, _, _⟩ := RelatedCandidate.sigma_project member
      have applied := family.leftApplies firsts
      rw [Closure.rename_id] at applied
      obtain ⟨_, rawDomain, _⟩ := representedDomain.inCorrespondingSlots layouts.symmAtId
      obtain ⟨_, rawClosure, closures⟩ := representedClosure.inCorrespondingSlots layouts.symmAtId
      obtain ⟨_, projectedRaw, firstLayouts⟩ := projected.reindexLexical (rawPair.correspondsAtId pairRun layouts).symm
      cases rawFirst.deterministic projectedRaw
      obtain ⟨_, opened, _⟩ := applied.reindexLexical closures firstLayouts
      exact ⟨_, _, _, rawDomain, rawClosure, opened, lexicalFiber.reevaluates opened (.lam rawClosure)
        (lexicalFirst.reevaluates rawFirst (lexicalPair.reevaluates rawPair (captured.realizesValues wellFormed)))⟩

/-- In captured slots, both fibers of transport use the endpoints of
    the replayed proof type, including for a computed proof expression. -/
theorem _root_.Tartlet.Semantics.Instantiates.transportTypes {context : SemanticContext n}
    {lexical : SemanticContext slots} {env : Environment n slots}
    {D first last : Value slots} {p F : Value n}
    (captured : Instantiates context telescope env) (wellFormed : Context.WellFormed telescope lexical)
    (ambient : context.WellFormed) (proof : Synthesizes lexical expression proofTerm (.eq D first last))
    (family : FormsFamily lexical motiveExpr D motiveTerm motive level)
    (oldStart : Applies motive first source) (oldFinish : Applies motive last target)
    (actualProof : Evaluates env proofTerm p) (actualMotive : Evaluates env motiveTerm F) :
    ∃ A a b X Y, Value.Reevaluates env (.eq D first last) (.eq A a b) ∧
      Applies F a X ∧ Applies F b Y ∧ Value.Reevaluates env source X ∧ Value.Reevaluates env target Y ∧
      (p = .same → Conversion.TypesAgree X Y) := by
  obtain ⟨_, layouts, assigned⟩ := captured.relatedSlots wellFormed ambient
  have tracked := wellFormed.tracked
  have theoremProof := (TypingDerivation.synth proof).verified tracked
  have carrier := theoremProof.output.equalityParts.1
  have support := (proof.supportedType tracked.typeSupport tracked.valueSupport).1
  have known := ((TypingDerivation.motive family).verified ⟨tracked, carrier, support⟩).comparisons
  obtain ⟨_, _, proofRun, proofOther, _, _, _, size, lhs, rhs, interpreted, proofMember⟩ :=
    proof.relatedEvaluation theoremProof.comparisons assigned
  cases proofRun.deterministic proofOther
  cases lhs.deterministic rhs
  cases lhs with
  | eq domain start finish =>
    cases interpreted with
    | eq domainModel startMember finishMember =>
      rename_i candidate
      obtain ⟨_, _, motiveRun, motiveOther, motives⟩ := family.relatedEvaluation known assigned
        ⟨_, _, candidate, size, domain, domain, domainModel⟩
      cases motiveRun.deterministic motiveOther
      have model : InterpretedAt .standard (max size (level + 1))
          (candidate.pi (motiveCodomains .standard level candidate)) :=
        .pi (InterpretedAt.raise domainModel (Nat.le_max_left _ _))
          (fun _ => .sort (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)))
      have members : RelatedMotive .standard candidate level _ _ :=
        motives.member (.pi domain (.syntax (.extend .empty .universe)))
          (.pi domain (.syntax (.extend .empty .universe))) model
      have modeledStart := members.leftApplies id startMember
      have modeledFinish := members.leftApplies id finishMember
      rw [Value.rename_id] at modeledStart modeledFinish
      obtain ⟨_, rawDomain, _⟩ := domain.inCorrespondingSlots layouts.symmAtId
      obtain ⟨_, rawStart, starts⟩ := start.inCorrespondingSlots layouts.symmAtId
      obtain ⟨_, rawFinish, finishes⟩ := finish.inCorrespondingSlots layouts.symmAtId
      have motives := (actualMotive.correspondsAtId motiveRun layouts).symm
      obtain ⟨_, left, leftLayout⟩ := modeledStart.reindexLexical motives starts
      obtain ⟨_, right, rightLayout⟩ := modeledFinish.reindexLexical motives finishes
      have motiveReplay := family.evaluates.reevaluates actualMotive (captured.realizesValues wellFormed)
      refine ⟨_, _, _, _, _, .eq rawDomain rawStart rawFinish, left, right,
        oldStart.reevaluates left motiveReplay rawStart, oldFinish.reevaluates right motiveReplay rawFinish, ?_⟩
      intro same
      cases same
      have reflected := actualProof.correspondsAtId proofRun layouts
      cases reflected
      change EqualityEvidence _ _ _ _ _ _ _ _ _ at proofMember
      simp only [Value.rename_id] at proofMember
      cases proofMember with
      | same forward _ =>
        have start := members.leftApplies id forward
        have finish := members.rightApplies id forward
        rw [Value.rename_id] at start finish
        have compares := (members.fiber id forward).relation.typesAgree
        rw [← modeledStart.deterministic start, ← modeledFinish.deterministic finish] at compares
        exact compares.reindexLexical leftLayout rightLayout

/-- Convertible valid function types have convertible fibers at the
    same actual argument. The argument can be justified at a third valid
    type that agrees with the caller's domain. -/
theorem _root_.Tartlet.Semantics.ValidType.piFiberAgreement {context : SemanticContext n}
    {A B Q a X : Value n} {C D : Closure n}
    (left : ValidType context (.pi A C)) (right : ValidType context (.pi B D))
    (ambient : context.WellFormed) (types : Conversion.TypesAgree (.pi A C) (.pi B D))
    (supplied : ValidType context Q) (arg : Denotes context Q a) (domain : Conversion.TypesAgree Q A)
    (atLeft : AppliesClosure C a X) : ∃ Y, AppliesClosure D a Y ∧ Conversion.TypesAgree X Y := by
  obtain ⟨_, contexts, tracked⟩ := ambient.represented
  obtain ⟨_, leftLayout, leftType, _⟩ := left.represented contexts tracked
  obtain ⟨_, rightLayout, rightType, _⟩ := right.represented contexts tracked
  obtain ⟨_, argLayout, argType, support⟩ := supplied.represented contexts tracked
  obtain ⟨_, values, operand, _⟩ := arg.represented contexts tracked argLayout argType support
  simp only [Value.rename_id] at leftLayout rightLayout argLayout values
  have functionTypes := types.reindexLexical leftLayout rightLayout
  cases leftLayout with
  | pi leftDomains leftBodies =>
    cases rightLayout with
    | pi _ rightBodies =>
      obtain ⟨_, declaredDomain, _, _⟩ := leftType.piParts
      have expectedDomain := domain.reindexLexical argLayout leftDomains
      have atDomain := operand.convert declaredDomain.stable declaredDomain.replay
        (TrackedType.compare tracked.computed argType declaredDomain expectedDomain)
      obtain ⟨_, _, argModel, argMember⟩ := StableOperand.at_replay atDomain.stable tracked.computed
        atDomain.typeReplay atDomain.valueReplay
      obtain ⟨_, _, joint⟩ := TrackedType.compare tracked.computed leftType rightType functionTypes
        tracked.computed tracked.computed leftType.replay rightType.replay
      cases joint with
      | pi domains _fibers =>
        rename_i family
        have arguments := (InterpretedAt.holds_iff_shared argModel domains (.inl rfl) id).mp argMember
        have leftOpened := family.leftApplies arguments
        have rightOpened := family.rightApplies arguments
        rw [Closure.rename_id] at leftOpened rightOpened
        obtain ⟨_, openedLeft, layoutL⟩ := leftOpened.reindexLexical leftBodies.symm values.symm
        obtain ⟨_, openedRight, layoutR⟩ := rightOpened.reindexLexical rightBodies.symm values.symm
        cases atLeft.deterministic openedLeft
        exact ⟨_, openedRight, (family.fiber arguments).relation.typesAgree.reindexLexical layoutL layoutR⟩

end Tartlet.Proofs
