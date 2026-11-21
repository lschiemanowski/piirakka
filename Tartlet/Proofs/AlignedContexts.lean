import Tartlet.Proofs.DependentRechecking

/-!
# Comparing the original and rechecked contexts

Reforming a binder may change its semantic type while keeping it
convertible. Paired slots retain their relation under substitution.
A comparison made at a common assignment then gives agreement at
the actual values in the two contexts.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

private theorem RelatedSubstitution.flip {context : SemanticContext n}
    {s t leftEnv rightEnv : Environment m n}
    (substitution : RelatedSubstitution .standard context s t leftEnv rightEnv) :
    RelatedSubstitution .standard context t s rightEnv leftEnv := by
  refine ⟨substitution.rightReevaluation, substitution.leftReevaluation, ?_⟩
  intro slot
  obtain ⟨_, _, relation, level, left, right, model, member⟩ := substitution.lookup slot
  exact ⟨_, _, relation.flip, level, right, left, model.flip, member⟩

theorem RelatedSubstitution.rightDiagonal {context : SemanticContext n}
    {s t leftEnv rightEnv : Environment m n}
    (substitution : RelatedSubstitution .standard context s t leftEnv rightEnv) :
    RelatedSubstitution .standard context t t rightEnv rightEnv :=
  substitution.flip.leftDiagonal

structure AlignedContexts (source target : SemanticContext n) : Prop where
  original : ReplayContext source
  revised : TrackedContext target
  related : RelatedSubstitution .standard source source.values target.values source.values target.values
  declarations : ∀ slot, DiagonalTypeComparison source target (source.types.lookup slot) (target.types.lookup slot)
  reflected : ∀ slot, source.Reflected slot ↔ target.Reflected slot

theorem AlignedContexts.refl {context : SemanticContext n} (tracked : TrackedContext context) :
    AlignedContexts context context :=
  ⟨tracked.replayContext, tracked, tracked.computed, fun slot => DiagonalTypeComparison.identical (tracked.declaration slot).stable,
    fun _ => Iff.rfl⟩

theorem AlignedContexts.bindings {source target : SemanticContext n}
    (contexts : AlignedContexts source target) : BindingComparison source target :=
  fun slot {_ _} _ _ => contexts.declarations slot

private theorem SemanticContext.reflectedBindSucc {context : SemanticContext n} {type : Value n} (slot : Fin n) :
    (context.bind type).Reflected slot.succ ↔ context.Reflected slot := by
  constructor
  · rintro ⟨stored, found⟩
    have original : (context.values.lookup slot).weaken = .neutral stored (.var slot.succ) := by
      simpa only [SemanticContext.bind, Environment.lookup, Fin.cases_succ, Environment.weaken,
        Environment.lookup_rename, Value.weaken] using found
    exact Value.reflected_of_weaken original
  · exact SemanticContext.Reflected.extendScope rfl

theorem AlignedContexts.bind {source target : SemanticContext n} {A B : Value n}
    (contexts : AlignedContexts source target)
    (sourceType : StableType source A) (sourceReplay : Value.Reevaluates source.values A A)
    (targetType : TrackedType target B) (targetSupport : B.Supported target.Reflected)
    (types : DiagonalTypeComparison source target A B) :
    AlignedContexts (source.bind A) (target.bind B) := by
  obtain ⟨_, _, relation, level, lhs, rhs, model⟩ := sourceType contexts.related
  cases sourceReplay.deterministic lhs
  obtain ⟨_, _, atTarget⟩ := types contexts.related.rightDiagonal contexts.revised.computed rhs targetType.replay
  obtain ⟨joint, shared⟩ := model.compose_at_left_level atTarget
  have reflected : joint.holds Fin.succ A.freshNeutral B.freshNeutral := by
    simpa only [Value.rename_id, Function.comp_id] using joint.fresh (id : Renaming n n)
  have member := (model.holds_iff_shared shared (.inl rfl) Fin.succ).mpr reflected
  have firstReplay : Value.Reevaluates source.values.weaken A A.weaken :=
    Value.Reevaluates.renameTarget sourceReplay Fin.succ
  have secondReplay := Value.Reevaluates.renameTarget rhs Fin.succ
  have related := (contexts.related.rename Fin.succ).bind
    ⟨_, _, relation.reindex Fin.succ, level, firstReplay, secondReplay, model.reindex Fin.succ, member⟩
  refine ⟨contexts.original.bind sourceType sourceReplay, contexts.revised.bind targetType targetSupport, related, ?_, ?_⟩
  · intro slot
    refine Fin.cases (DiagonalTypeComparison.weakenBinding types) (fun earlier => ?_) slot
    simpa only [SemanticContext.bind, Environment.lookup, Fin.cases_succ, Environment.weaken,
      Environment.lookup_rename, Value.weaken] using
      (DiagonalTypeComparison.weakenBinding (L := A) (R := B) (contexts.declarations earlier))
  · intro slot
    refine Fin.cases ?_ (fun earlier => ?_) slot
    · exact Iff.intro (fun _ => ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩)
    · exact (SemanticContext.reflectedBindSucc earlier).trans
        ((contexts.reflected earlier).trans (SemanticContext.reflectedBindSucc earlier).symm)

theorem AlignedContexts.typesAgreeAt {source target : SemanticContext n} {A B : Value n}
    (contexts : AlignedContexts source target)
    (stable : StableType source A) (left : Value.Reevaluates source.values A A)
    (right : Value.Reevaluates target.values B B)
    (types : DiagonalTypeComparison source target A B) :
    Conversion.TypesAgree A B := by
  obtain ⟨_, _, _, _, lhs, rhs, model⟩ := stable contexts.related
  cases left.deterministic lhs
  obtain ⟨_, _, next⟩ := types contexts.related.rightDiagonal contexts.revised.computed rhs right
  obtain ⟨joint, _⟩ := model.compose_at_left_level next
  exact joint.typesAgree

theorem AlignedContexts.typesAgree {source target : SemanticContext n} {A B : Value n}
    (contexts : AlignedContexts source target)
    (left : TrackedType source A) (right : TrackedType target B)
    (types : DiagonalTypeComparison source target A B) :
    Conversion.TypesAgree A B :=
  contexts.typesAgreeAt left.stable left.replay right.replay types

theorem AlignedContexts.compareTypes {source target : SemanticContext n} {A B : Value n}
    (contexts : AlignedContexts source target)
    (left : TrackedType source A) (right : TrackedType target B)
    (agreement : Conversion.TypesAgree A B) : DiagonalTypeComparison source target A B := by
  obtain ⟨_, _, readLeft, readRight, same⟩ := agreement
  exact readLeft.compares readRight same left.stable right.stable contexts.bindings
    (QuotedComparisons.of_spineOrigins (QuotedSpineOrigins.ofEvidence ⟨contexts.original.computed, left⟩)
      (QuotedSpineOrigins.ofEvidence ⟨contexts.revised.computed, right⟩))

private theorem InterpretedAt.composeMembers {A B C a b c : Value n}
    {R : RelatedCandidate A B} {S : RelatedCandidate B C}
    (first : InterpretedAt .standard i R) (second : InterpretedAt .standard j S)
    (left : R.holds id a b) (right : S.holds id b c) :
    RelatedReadBack A C a c := by
  obtain ⟨joint, joined⟩ := first.compose_at_left_level second
  have revised := (first.holds_iff_composable second id).mpr right
  exact joint.reifyAtIdentity ((first.holds_iff_shared joined (.inl rfl) id).mp (first.transitive left revised))

theorem AlignedContexts.valuesAgree {source target : SemanticContext n} {A B a b : Value n}
    (contexts : AlignedContexts source target)
    (left : TrackedOperand source A a) (right : TrackedOperand target B b)
    (values : DiagonalValueComparison source target A B a b) :
    RelatedReadBack A B a b := by
  obtain ⟨_, _, runL, runR, _, _, _, _, typeL, typeR, model, member⟩ := left.stable contexts.related
  cases left.valueReplay.deterministic runL
  cases left.typeReplay.deterministic typeL
  obtain ⟨_, _, next, nextMember⟩ := values contexts.related.rightDiagonal contexts.revised.computed
    typeR right.typeReplay runR right.valueReplay
  exact model.composeMembers next member nextMember

theorem AlignedContexts.lookupAgreement {source target : SemanticContext n}
    (contexts : AlignedContexts source target) (slot : Fin n) :
    Conversion.TypesAgree (source.types.lookup slot) (target.types.lookup slot) ∧
    RelatedReadBack (source.types.lookup slot) (target.types.lookup slot) (source.values.lookup slot)
      (target.values.lookup slot) := by
  have left := contexts.original.types.lookup slot
  have right := contexts.revised.declaration slot
  have comparison : DiagonalTypeComparison source target (source.types.lookup slot) (target.types.lookup slot) :=
    contexts.declarations slot
  refine ⟨contexts.typesAgreeAt (fun sub => (sub.lookup slot).type) left right.replay comparison, ?_⟩
  obtain ⟨_, _, _, _, lhs, rhs, model, member⟩ := contexts.related.lookup slot
  cases left.deterministic lhs
  obtain ⟨_, _, next⟩ := comparison contexts.related.rightDiagonal contexts.revised.computed rhs right.replay
  obtain ⟨joint, joined⟩ := model.compose_at_left_level next
  exact joint.reifyAtIdentity ((model.holds_iff_shared joined (.inl rfl) id).mp member)

/-- A reflected source variable synthesizes in the revised context at
    the corresponding declaration, with related type and value. -/
theorem AlignedContexts.recheckReflected {source target : SemanticContext n} {stored : Value n}
    (contexts : AlignedContexts source target) (spine : SpineOrigin source stored (.var slot)) :
    Synthesizes target (.var slot) (.var slot) (target.types.lookup slot) ∧
    Evaluates target.values (.var slot) (target.values.lookup slot) ∧
    Conversion.TypesAgree stored (target.types.lookup slot) ∧
    RelatedReadBack stored (target.types.lookup slot) (.neutral stored (.var slot)) (target.values.lookup slot) := by
  cases spine with
  | var found =>
    obtain ⟨types, values⟩ := contexts.lookupAgreement slot
    rw [found] at values
    exact ⟨.var slot, .var slot, types, values⟩

theorem AlignedContexts.compareReflected {source target : SemanticContext n} {stored : Value n}
    (contexts : AlignedContexts source target) (spine : SpineOrigin source stored (.var slot)) :
    DiagonalValueComparison source target stored (target.types.lookup slot)
      (.neutral stored (.var slot)) (target.values.lookup slot) := by
  cases spine with
  | var found =>
    obtain ⟨_, foundTarget⟩ := (contexts.reflected slot).mp ⟨_, found⟩
    rw [foundTarget]
    exact DiagonalValueComparison.variable found (contexts.declarations slot)

/-- At a universe, read-back of a rechecked neutral also re-forms its
    quoted type code. Conversion identifies the exact universe level. -/
theorem ReformedReadBackAt.ofNeutralCode {context : SemanticContext n} {original revised : Value n}
    (typed : Synthesizes context normal.eraseLevels term inferred)
    (evaluated : Evaluates context.values term revised)
    (types : Conversion.TypesAgree (.universe level) inferred)
    (values : RelatedReadBack (.universe level) inferred original revised) :
    ReformedReadBackAt context normal level original revised := by
  cases (RigidType.universe level).eq_of_agrees types
  obtain ⟨_, _, left, right, same⟩ := values
  cases left with
  | neutral impossible _ => exact impossible.elim
  | «universe» _ before =>
    cases right with
    | neutral impossible _ => exact impossible.elim
    | «universe» _ after => exact ⟨_, .type typed evaluated, _, _, before, after, same⟩

theorem AlignedContexts.reformReflected {source target : SemanticContext n}
    (contexts : AlignedContexts source target) (spine : SpineOrigin source (.universe level) (.var slot)) :
    ReformedReadBackAt target (.var slot) level (.neutral (.universe level) (.var slot)) (target.values.lookup slot) := by
  obtain ⟨typed, evaluated, types, values⟩ := contexts.recheckReflected spine
  exact ReformedReadBackAt.ofNeutralCode typed evaluated types values

/-- The explicit Absurd annotation in the quote rechecks using the
    reconstructed neutral as a term at Absurd. -/
theorem RecheckedReadBack.ofAbsurdNeutral {context : SemanticContext n} {original revised : Value n}
    (typed : Synthesizes context normal.eraseLevels term inferred)
    (evaluated : Evaluates context.values term revised) (types : Conversion.TypesAgree .absurd inferred)
    (values : RelatedReadBack .absurd inferred original revised) :
    RecheckedReadBack context (.the .absurd normal) .absurd .absurd original := by
  cases RigidType.absurd.eq_of_agrees types
  have exactType := Conversion.TypesAgree.refl (ReadsType.absurd (n := n))
  have checked := Checks.conv typed exactType
  have annotated := Synthesizes.ann (.type .absurd .absurd) checked
  exact ⟨.the .absurd term, revised, .conv annotated exactType, .the .absurd evaluated, values⟩

end Tartlet.Proofs
