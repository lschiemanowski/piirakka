import Tartlet.Proofs.AlignedContexts

/-!
# Moving a typing derivation between telescopes

A telescope may reform its declarations as source syntax. When its
definitions keep the same elaborations, a substitution of the revised
telescope supplies the same lexical values to the original telescope.
The slot types are compared at that common assignment.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

structure TypingContextComparison (source target : SemanticContext n) : Prop where
  original : TrackedContext source
  revised : TrackedContext target
  reuse : ∀ {m} {s t left right : Environment m n},
    RelatedSubstitution .standard target s t left right →
    RelatedSubstitution .standard source s t left right
  declarations : ∀ slot, DiagonalTypeComparison source target (source.types.lookup slot) (target.types.lookup slot)

theorem TypingContextComparison.refl {context : SemanticContext n} (tracked : TrackedContext context) :
    TypingContextComparison context context :=
  ⟨tracked, tracked, fun sub => sub, fun slot => DiagonalTypeComparison.identical (tracked.declaration slot).stable⟩

private theorem InterpretedAt.holds_iff_square {A B C D : Value n}
    {R : RelatedCandidate A B} {S : RelatedCandidate C D}
    {L : RelatedCandidate A C} {T : RelatedCandidate B D}
    (source : InterpretedAt .standard i R) (target : InterpretedAt .standard j S)
    (left : InterpretedAt .standard k L) (right : InterpretedAt .standard l T)
    (ρ : Renaming n m) : R.holds ρ a b ↔ S.holds ρ a b := by
  obtain ⟨_, crossed⟩ := source.compose_at_left_level right
  exact (source.holds_iff_shared crossed (.inl rfl) ρ).trans
    ((left.flip.holds_iff_composable crossed ρ).symm.trans (left.flip.holds_iff_shared target (.inl rfl) ρ))

/-- Opening matched binders extends a reusable substitution with the
    same value on each side, even when the two domain codes differ. -/
theorem TypingContextComparison.bind {source target : SemanticContext n} {A B : Value n}
    (contexts : TypingContextComparison source target)
    (domain : TrackedType source A) (support : A.Supported source.Reflected)
    (revised : TrackedType target B) (revisedSupport : B.Supported target.Reflected)
    (types : DiagonalTypeComparison source target A B) :
    TypingContextComparison (source.bind A) (target.bind B) := by
  refine ⟨contexts.original.bind domain support, contexts.revised.bind revised revisedSupport, ?_, ?_⟩
  · intro _ s t left right substitution
    cases s with
    | extend s a =>
      cases t with
      | extend t b =>
        cases left with
        | extend left x =>
          cases right with
          | extend right y =>
            have leftSlot : Value.Reevaluates (s.extend a) B.freshNeutral x :=
              substitution.leftReevaluation.lookup 0
            have rightSlot : Value.Reevaluates (t.extend b) B.freshNeutral y :=
              substitution.rightReevaluation.lookup 0
            cases leftSlot.deterministic (.neutral (.var 0))
            cases rightSlot.deterministic (.neutral (.var 0))
            have targetPrefix := substitution.beforeBind
            have sourcePrefix := contexts.reuse targetPrefix
            obtain ⟨_, _, old, level, oldLeft, oldRight, model⟩ := domain.stable sourcePrefix
            obtain ⟨_, _, _, _, newLeft, newRight, revisedModel, member⟩ := substitution.bindArgument
            obtain ⟨_, _, prior⟩ := types sourcePrefix.leftDiagonal targetPrefix.leftDiagonal oldLeft newLeft
            obtain ⟨_, _, later⟩ := types sourcePrefix.rightDiagonal targetPrefix.rightDiagonal oldRight newRight
            exact sourcePrefix.bind ⟨_, _, old, level, oldLeft, oldRight, model,
              (model.holds_iff_square revisedModel prior later id).mpr member⟩
  · intro slot
    refine Fin.cases (DiagonalTypeComparison.weakenBinding types) (fun earlier => ?_) slot
    simpa only [SemanticContext.bind, Environment.lookup, Fin.cases_succ, Environment.weaken,
      Environment.lookup_rename, Value.weaken] using
        (DiagonalTypeComparison.weakenBinding (L := A) (R := B) (contexts.declarations earlier))

private theorem RelatedSubstitution.defineWithAssignment {context : SemanticContext n}
    {s t leftEnv rightEnv : Environment m n} {A value : Value n} {a b u v : Value m}
    (earlier : RelatedSubstitution .standard context s t leftEnv rightEnv)
    (typed : RelatedValueAt .standard s t A a b)
    (left : Value.Reevaluates s value a) (right : Value.Reevaluates t value b) :
    RelatedSubstitution .standard (context.define A value) (s.extend u) (t.extend v)
      (leftEnv.extend a) (rightEnv.extend b) := by
  refine ⟨.extend (earlier.leftReevaluation.underExtension u) (left.underExtension u),
    .extend (earlier.rightReevaluation.underExtension v) (right.underExtension v), ?_⟩
  intro slot
  refine Fin.cases (typed.underExtension u v) (fun prior => ?_) slot
  simpa only [SemanticContext.define, Environment.lookup, Fin.cases_succ, Environment.weaken,
    Environment.lookup_rename, Value.weaken] using (earlier.lookup prior).underExtension u v

private theorem DiagonalTypeComparison.weakenDefinition {source target : SemanticContext n}
    {A B X Y a b : Value n} (types : DiagonalTypeComparison source target A B) :
    DiagonalTypeComparison (source.define X a) (target.define Y b) A.weaken B.weaken := by
  intro _ s leftEnv rightEnv _ _ sub revised left right
  cases s <;> cases leftEnv <;> cases rightEnv
  exact types (sub.beforeExtension rfl rfl) (revised.beforeExtension rfl rfl)
    (left.pullback A Fin.succ (fun _ => rfl)) (right.pullback B Fin.succ (fun _ => rfl))

/-- Definitions preserve the comparison when their elaborations agree.
    The extra assignment slot is irrelevant to a transparent definition. -/
theorem TypingContextComparison.define {source target : SemanticContext n} {A B a b : Value n}
    (contexts : TypingContextComparison source target)
    (original : TrackedType source A) (support : A.Supported source.Reflected)
    (revised : TrackedType target B) (revisedSupport : B.Supported target.Reflected)
    (types : DiagonalTypeComparison source target A B)
    (left : Checks source expression A term) (leftEval : Evaluates source.values term a)
    (right : Checks target expression B term) (rightEval : Evaluates target.values term b) :
    TypingContextComparison (source.define A a) (target.define B b) := by
  have leftVerified := (TypingDerivation.check left).verified ⟨contexts.original, original, support⟩
  have rightVerified := (TypingDerivation.check right).verified ⟨contexts.revised, revised, revisedSupport⟩
  have leftOperand := contexts.original.trackCheck left leftVerified.comparisons original leftEval
  have rightOperand := contexts.revised.trackCheck right rightVerified.comparisons revised rightEval
  refine ⟨contexts.original.define original leftOperand support (leftEval.supported contexts.original.valueSupport),
    contexts.revised.define revised rightOperand revisedSupport (rightEval.supported contexts.revised.valueSupport),
    ?_, ?_⟩
  · intro _ s t leftEnv rightEnv substitution
    cases s with
    | extend s u =>
      cases t with
      | extend t v =>
        cases leftEnv with
        | extend leftEnv x =>
          cases rightEnv with
          | extend rightEnv y =>
            have targetPrefix : RelatedSubstitution .standard target s t leftEnv rightEnv :=
              substitution.beforeExtension rfl rfl
            have sourcePrefix := contexts.reuse targetPrefix
            obtain ⟨_, _, evalL, evalR, member⟩ :=
              left.relatedEvaluation leftVerified.comparisons sourcePrefix (original.stable sourcePrefix)
            have actualL : Value.Reevaluates (s.extend u) b.weaken x := substitution.leftReevaluation.lookup 0
            have actualR : Value.Reevaluates (t.extend v) b.weaken y := substitution.rightReevaluation.lookup 0
            cases actualL.deterministic ((rightEval.reevaluates evalL targetPrefix.leftReevaluation).underExtension u)
            cases actualR.deterministic ((rightEval.reevaluates evalR targetPrefix.rightReevaluation).underExtension v)
            exact sourcePrefix.defineWithAssignment member
              (leftEval.reevaluates evalL sourcePrefix.leftReevaluation)
              (leftEval.reevaluates evalR sourcePrefix.rightReevaluation)
  · intro slot
    refine Fin.cases (DiagonalTypeComparison.weakenDefinition types) (fun earlier => ?_) slot
    simpa only [SemanticContext.define, Environment.lookup, Fin.cases_succ, Environment.weaken,
      Environment.lookup_rename, Value.weaken] using
        (DiagonalTypeComparison.weakenDefinition (X := A) (Y := B) (a := a) (b := b) (contexts.declarations earlier))

theorem TypingContextComparison.cast {source target : SemanticContext n} {A B C D : Value n}
    (contexts : TypingContextComparison source target)
    (first : StableType source A) (second : StableType source B)
    (inferred : TrackedType target C) (expected : TrackedType target D)
    (actualTypes : DiagonalTypeComparison source target A C)
    (expectedTypes : DiagonalTypeComparison source target B D)
    (originalConversion : DiagonalTypeComparison source source A B) :
    Conversion.TypesAgree C D := by
  have world := contexts.revised.computed
  have original := contexts.reuse world
  obtain ⟨_, _, _, _, a, _, _⟩ := first original
  obtain ⟨_, _, _, _, b, _, _⟩ := second original
  obtain ⟨lhs, _, _⟩ := actualTypes original world a inferred.replay
  obtain ⟨rhs, _, _⟩ := expectedTypes original world b expected.replay
  obtain ⟨middle, _, _⟩ := originalConversion original original a b
  exact lhs.typesAgree.symm.trans (middle.typesAgree.trans rhs.typesAgree)

theorem TypingContextComparison.modelAtTarget {source target : SemanticContext n} {A B : Value n}
    (contexts : TypingContextComparison source target) (left : StableType source A)
    (right : TrackedType target B) (types : DiagonalTypeComparison source target A B) :
    ∃ X, Value.Reevaluates target.values A X ∧
      ∃ (joint : RelatedCandidate X B) (level : Nat), InterpretedAt .standard level joint := by
  have world := contexts.revised.computed
  have original := contexts.reuse world
  obtain ⟨_, _, _, _, replay, _, _⟩ := left original
  exact ⟨_, replay, types original world replay right.replay⟩

theorem TypingContextComparison.piShape {source target : SemanticContext n} {A B : Value n}
    (contexts : TypingContextComparison source target) (left : TrackedType source (.pi A C))
    (right : TrackedType target B) (types : DiagonalTypeComparison source target (.pi A C) B) :
    ∃ D E, B = .pi D E := by
  obtain ⟨_, replay, _, _, joint⟩ := contexts.modelAtTarget left.stable right types
  cases replay with
  | pi _ _ => cases joint; exact ⟨_, _, rfl⟩

theorem TypingContextComparison.sigmaShape {source target : SemanticContext n} {A B : Value n}
    (contexts : TypingContextComparison source target) (left : TrackedType source (.sigma A C))
    (right : TrackedType target B) (types : DiagonalTypeComparison source target (.sigma A C) B) :
    ∃ D E, B = .sigma D E := by
  obtain ⟨_, replay, _, _, joint⟩ := contexts.modelAtTarget left.stable right types
  cases replay with
  | sigma _ _ => cases joint; exact ⟨_, _, rfl⟩

theorem TypingContextComparison.eqShape {source target : SemanticContext n} {A B a b : Value n}
    (contexts : TypingContextComparison source target) (left : TrackedType source (.eq A a b))
    (right : TrackedType target B) (types : DiagonalTypeComparison source target (.eq A a b) B) :
    ∃ D c d, B = .eq D c d := by
  obtain ⟨_, replay, _, _, joint⟩ := contexts.modelAtTarget left.stable right types
  cases replay with
  | eq _ _ _ => cases joint; exact ⟨_, _, _, rfl⟩

theorem TypingContextComparison.sameEndpoints {source target : SemanticContext n} {X B c d : Value n}
    (contexts : TypingContextComparison source target) (proof : StableOperand source X .same)
    (expected : TrackedType target (.eq B c d))
    (types : DiagonalTypeComparison source target X (.eq B c d)) :
    Conversion.ValuesAgree B c d := by
  have world := contexts.revised.computed
  have original := contexts.reuse world
  obtain ⟨_, _, _, _, replay, _, _⟩ := (StableOperand.type proof) original
  obtain ⟨_, _, model, member⟩ := proof.at_replay original replay .same
  obtain ⟨_, _, joint⟩ := types original world replay expected.replay
  obtain ⟨_, _, targetModel⟩ := StableType.at_replay expected.stable world expected.replay
  have crossed := (model.holds_iff_shared joint (.inl rfl) id).mp member
  have same := (joint.holds_iff_shared targetModel (.inr rfl) id).mp crossed
  cases targetModel with
  | eq carrier _ _ =>
    change EqualityEvidence _ _ _ _ _ _ _ .same .same at same
    simp only [Value.rename_id] at same
    cases same with
    | same endpoints _ => exact RelatedCandidate.reifyAtIdentity _ endpoints

theorem TypingContextComparison.rigid {source target : SemanticContext n} {A B : Value n}
    (contexts : TypingContextComparison source target) (head : RigidType A)
    (left : TrackedType source A) (right : TrackedType target B)
    (types : DiagonalTypeComparison source target A B) : A = B := by
  obtain ⟨_, replay, joint, _, _⟩ := contexts.modelAtTarget left.stable right types
  cases head <;> cases replay
  all_goals first
    | exact RigidType.nat.eq_of_agrees joint.typesAgree
    | exact RigidType.atom.eq_of_agrees joint.typesAgree
    | exact RigidType.trivial.eq_of_agrees joint.typesAgree
    | exact RigidType.absurd.eq_of_agrees joint.typesAgree
    | exact (RigidType.universe _).eq_of_agrees joint.typesAgree

/-- Two occurrences of the same elaboration evaluate identically at a
    common assignment. The result comparison therefore uses its type
    comparison and the original term's self-membership. -/
theorem TypingContextComparison.sameEvaluation {source target : SemanticContext n} {A B a b : Value n}
    (contexts : TypingContextComparison source target)
    (original : StableOperand source A a) (types : DiagonalTypeComparison source target A B)
    (left : Evaluates source.values term a) (right : Evaluates target.values term b)
    (existsEval : ∀ {m} {s env : Environment m n}, RelatedSubstitution .standard source s s env env →
      ∃ value, Evaluates env term value) :
    DiagonalValueComparison source target A B a b := by
  intro _ _ _ _ _ _ _ _ sub revised typeL typeR valL valR
  have shared := contexts.reuse revised
  cases sub.leftReevaluation.deterministic shared.leftReevaluation
  obtain ⟨_, evaluated⟩ := existsEval sub
  cases valL.deterministic (left.reevaluates evaluated sub.leftReevaluation)
  cases valR.deterministic (right.reevaluates evaluated revised.leftReevaluation)
  obtain ⟨_, _, modeled, member⟩ := original.at_replay sub typeL (left.reevaluates evaluated sub.leftReevaluation)
  obtain ⟨_, _, joint⟩ := types sub revised typeL typeR
  exact ⟨_, _, joint, (modeled.holds_iff_shared joint (.inl rfl) id).mp member⟩

theorem TypingContextComparison.checkedValues {source target : SemanticContext n} {A B a b : Value n}
    (contexts : TypingContextComparison source target)
    (expected : TrackedType source A) (support : A.Supported source.Reflected)
    (typed : Checks source expression A term) (types : DiagonalTypeComparison source target A B)
    (left : Evaluates source.values term a) (right : Evaluates target.values term b) :
    TrackedOperand source A a ∧ DiagonalValueComparison source target A B a b := by
  have checked := (TypingDerivation.check typed).verified ⟨contexts.original, expected, support⟩
  have operand := contexts.original.trackCheck typed checked.comparisons expected left
  refine ⟨operand, contexts.sameEvaluation operand.stable types left right ?_⟩
  intro _ _ _ sub
  obtain ⟨_, _, run, _, _⟩ := typed.relatedEvaluation checked.comparisons sub (expected.stable sub)
  exact ⟨_, run⟩

theorem TypingContextComparison.synthesizedValues {source target : SemanticContext n} {A B a b : Value n}
    (contexts : TypingContextComparison source target)
    (typed : Synthesizes source expression term A) (types : DiagonalTypeComparison source target A B)
    (left : Evaluates source.values term a) (right : Evaluates target.values term b) :
    TrackedOperand source A a ∧ DiagonalValueComparison source target A B a b := by
  have synthesis := (TypingDerivation.synth typed).verified contexts.original
  have operand := contexts.original.trackSynthesis typed synthesis.comparisons left
  refine ⟨operand, contexts.sameEvaluation operand.stable types left right ?_⟩
  intro _ _ _ sub
  obtain ⟨_, _, run, _, _⟩ := typed.relatedEvaluation synthesis.comparisons sub
  exact ⟨_, run⟩

theorem DiagonalTypeComparison.piFibers {source target : SemanticContext n}
    {A B a b : Value n} {C D : Closure n}
    (first : StableType source (.pi A C)) (second : StableType target (.pi B D))
    (types : DiagonalTypeComparison source target (.pi A C) (.pi B D))
    (argL : StableOperand source A a) (argR : StableOperand target B b)
    (arguments : DiagonalValueComparison source target A B a b)
    (leftApplied : AppliesClosure C a X) (rightApplied : AppliesClosure D b Y) :
    DiagonalTypeComparison source target X Y := by
  intro _ _ _ _ _ _ sub revised left right
  obtain ⟨_, _, _, _, typeL, _, _⟩ := first sub
  obtain ⟨_, _, _, _, typeR, _, _⟩ := second revised
  obtain ⟨_, _, evalL, _, _⟩ := argL sub
  obtain ⟨_, _, evalR, _, _⟩ := argR revised
  cases typeL with
  | pi domainL closureL =>
    cases typeR with
    | pi domainR closureR =>
      obtain ⟨_, _, joint⟩ := types sub revised (.pi domainL closureL) (.pi domainR closureR)
      obtain ⟨_, _, argModel, members⟩ := arguments sub revised domainL domainR evalL evalR
      cases joint with
      | pi domain fibers =>
        rename_i family
        cases InterpretedAt.unique domain argModel
        have atL := family.leftApplies members
        have atR := family.rightApplies members
        rw [Closure.rename_id] at atL atR
        cases left.deterministic (leftApplied.reevaluates atL (.lam closureL) evalL)
        cases right.deterministic (rightApplied.reevaluates atR (.lam closureR) evalR)
        exact ⟨_, _, fibers members⟩

end Tartlet.Proofs
