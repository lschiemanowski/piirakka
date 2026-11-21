import Tartlet.Proofs.EvaluationStrengthening
import Tartlet.Proofs.ReadBack

/-!
# Reflecting read-back along ambient renaming

Read-back of renamed values stays in the image of the renaming. In
the function and type-family cases the fresh variable extends that image
with one slot, and ambient reflection recovers the application there.
-/

namespace Tartlet.Semantics

theorem Applies.beforeRenameAtFresh {f A : Value n} (ρ : Renaming n m)
    (run : Applies (f.rename ρ).weaken (A.rename ρ).freshNeutral result) :
    ∃ original, Applies f.weaken A.freshNeutral original ∧ original.rename ρ.lift = result :=
  run.beforeRename ρ.lift f.weaken A.freshNeutral (f.weaken_rename ρ) (A.freshNeutral_rename ρ)

private def ReflectType (A : Value m) (term : Term m) : Prop :=
  ∀ {n} (ρ : Renaming n m) (source : Value n), source.rename ρ = A →
    ∃ original, ReadsType source original ∧ original.rename ρ = term

private def ReflectTerm (A a : Value m) (term : Term m) : Prop :=
  ∀ {n} (ρ : Renaming n m) (source value : Value n), source.rename ρ = A → value.rename ρ = a →
    ∃ original, ReadsTerm source value original ∧ original.rename ρ = term

private def ReflectNeutral (head : Neutral m) (term : Term m) : Prop :=
  ∀ {n} (ρ : Renaming n m) (source : Neutral n), source.rename ρ = head →
    ∃ original, ReadsNeutral source original ∧ original.rename ρ = term

local macro "reflect_binder_type " tag:term : tactic =>
  `(tactic| (
    intro _ _ _ _ _ _ _ codomainRun _ domainIH bodyIH _ ρ source same
    cases source <;> simp [Value.rename] at same
    rename_i domain codomain
    obtain ⟨domainEq, codomainEq⟩ := same
    cases domainEq
    cases codomainEq
    obtain ⟨_, domainRead, quotedDomainEq⟩ := domainIH ρ domain rfl
    cases quotedDomainEq
    obtain ⟨_, applied, equality⟩ :=
      Applies.beforeRenameAtFresh (f := .lam codomain) ρ codomainRun
    obtain ⟨_, bodyRead, quotedBodyEq⟩ := bodyIH ρ.lift _ equality
    cases quotedBodyEq
    exact ⟨_, $tag domainRead applied bodyRead, rfl⟩))

local macro "reflect_terminal_type " tag:term : tactic =>
  `(tactic| (
    intro _ _ ρ source same
    cases source <;> simp [Value.rename] at same
    exact ⟨_, $tag, rfl⟩))

local macro "reflect_readback " recursor:ident derivation:ident : tactic =>
  `(tactic| (
    refine $recursor
      (motive_1 := fun type term _ => ReflectType type term)
      (motive_2 := fun type value term _ => ReflectTerm type value term)
      (motive_3 := fun neutral term _ => ReflectNeutral neutral term)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ $derivation
    · reflect_terminal_type ReadsType.nat
    · reflect_terminal_type ReadsType.atom
    · reflect_terminal_type ReadsType.trivial
    · reflect_terminal_type ReadsType.absurd
    · intro _ level _ ρ source same
      cases source <;> simp [Value.rename] at same
      cases same
      exact ⟨_, .universe level, rfl⟩
    · reflect_binder_type ReadsType.pi
    · reflect_binder_type ReadsType.sigma
    · intro _ _ _ _ _ _ _ _ _ _ typeIH firstIH lastIH _ ρ source same
      cases source <;> simp [Value.rename] at same
      rename_i carrier left right
      obtain ⟨carrierEq, leftEq, rightEq⟩ := same
      cases carrierEq
      cases leftEq
      cases rightEq
      obtain ⟨_, carrierRead, quotedCarrierEq⟩ := typeIH ρ carrier rfl
      cases quotedCarrierEq
      obtain ⟨_, leftRead, quotedLeftEq⟩ := firstIH ρ carrier left rfl rfl
      cases quotedLeftEq
      obtain ⟨_, rightRead, quotedRightEq⟩ := lastIH ρ carrier right rfl rfl
      cases quotedRightEq
      exact ⟨_, .eq carrierRead leftRead rightRead, rfl⟩
    · intro _ _ _ _ _ ih _ ρ source same
      cases source <;> simp [Value.rename] at same
      rename_i stored head
      cases stored <;> simp [Value.rename] at same
      obtain ⟨_, headEq⟩ := same
      cases headEq
      obtain ⟨_, read, quotedHeadEq⟩ := ih ρ head rfl
      cases quotedHeadEq
      exact ⟨_, .neutral read, rfl⟩
    · intro _ _ ρ source value typeEq valueEq
      cases source <;> simp [Value.rename] at typeEq
      cases value <;> simp [Value.rename] at valueEq
      exact ⟨_, .zero, rfl⟩
    · intro _ _ _ _ ih _ ρ source value typeEq valueEq
      cases source <;> simp [Value.rename] at typeEq
      cases value <;> simp [Value.rename] at valueEq
      obtain ⟨_, read, quotedPredecessorEq⟩ := ih ρ .nat _ rfl valueEq
      cases quotedPredecessorEq
      exact ⟨_, .add1 read, rfl⟩
    · intro _ _ _ ρ source value typeEq _
      cases source <;> simp [Value.rename] at typeEq
      exact ⟨_, .sole value, rfl⟩
    · intro _ symbol _ ρ source value typeEq valueEq
      cases source <;> simp [Value.rename] at typeEq
      cases value <;> simp [Value.rename] at valueEq
      cases valueEq
      exact ⟨_, .quote symbol, rfl⟩
    · intro _ _ _ _ _ ρ source value typeEq valueEq
      cases source <;> simp [Value.rename] at typeEq
      cases value <;> simp [Value.rename] at valueEq
      exact ⟨_, .same, rfl⟩
    · intro _ _ _ level _ ih _ ρ source value typeEq valueEq
      cases source <;> simp [Value.rename] at typeEq
      cases typeEq
      obtain ⟨_, read, quotedTypeEq⟩ := ih ρ value valueEq
      cases quotedTypeEq
      exact ⟨_, .universe level read, rfl⟩
    · intro _ _ _ _ _ _ _ typeRun fnRun _ ih _ ρ source value typeEq valueEq
      cases source <;> simp [Value.rename] at typeEq
      rename_i domain codomain
      obtain ⟨domainEq, codomainEq⟩ := typeEq
      cases domainEq
      cases codomainEq
      cases valueEq
      obtain ⟨_, opened, bodyType⟩ := Applies.beforeRenameAtFresh (f := .lam codomain) ρ typeRun
      obtain ⟨_, applied, bodyValue⟩ := Applies.beforeRenameAtFresh ρ fnRun
      obtain ⟨_, read, quotedBodyEq⟩ := ih ρ.lift _ _ bodyType bodyValue
      cases quotedBodyEq
      exact ⟨_, .lam opened applied read, rfl⟩
    · intro _ _ _ _ _ _ _ _ _ firstRun typeRun secondRun _ _ firstIH secondIH _ ρ source value typeEq valueEq
      cases source <;> simp [Value.rename] at typeEq
      rename_i domain codomain
      obtain ⟨domainEq, codomainEq⟩ := typeEq
      cases domainEq
      cases codomainEq
      cases valueEq
      obtain ⟨_, first, firstValueEq⟩ := ProjectsFirst.beforeRename ρ firstRun
      cases firstValueEq
      obtain ⟨_, last, lastValueEq⟩ := secondRun.beforeRename ρ value rfl
      cases lastValueEq
      obtain ⟨_, opened, fiberEq⟩ := typeRun.beforeRename ρ (.lam codomain) _ rfl rfl
      cases fiberEq
      obtain ⟨_, firstRead, quotedFirstEq⟩ := firstIH ρ domain _ rfl rfl
      cases quotedFirstEq
      obtain ⟨_, lastRead, quotedLastEq⟩ := secondIH ρ _ _ rfl rfl
      cases quotedLastEq
      exact ⟨_, .pair first opened last firstRead lastRead, rfl⟩
    · intro _ _ _ _ ih _ ρ source value typeEq valueEq
      cases source <;> simp [Value.rename] at typeEq
      cases value <;> simp [Value.rename] at valueEq
      rename_i stored head
      cases stored <;> simp [Value.rename] at valueEq
      cases valueEq
      obtain ⟨_, read, quotedHeadEq⟩ := ih ρ head rfl
      cases quotedHeadEq
      exact ⟨_, .absurd read, rfl⟩
    · intro _ expected _ _ _ plain _ ih _ ρ source value typeEq valueEq
      cases value <;> simp [Value.rename] at valueEq
      rename_i stored head
      obtain ⟨_, headEq⟩ := valueEq
      cases headEq
      have originalPlain : PlainNeutralType source := by
        cases typeEq
        cases source <;> exact plain
      obtain ⟨_, read, quotedHeadEq⟩ := ih ρ head rfl
      cases quotedHeadEq
      exact ⟨_, .neutral originalPlain read, rfl⟩
    · intro _ _ _ ρ source same
      cases source <;> simp [Neutral.rename] at same
      cases same
      exact ⟨_, .var _, rfl⟩
    · intro _ _ _ _ _ _ _ fnIH argIH _ ρ source same
      cases source <;> simp [Neutral.rename] at same
      rename_i fn arg
      obtain ⟨functionEq, argumentEq⟩ := same
      cases functionEq
      cases argumentEq
      obtain ⟨_, fnRead, quotedFunctionEq⟩ := fnIH ρ fn rfl
      cases quotedFunctionEq
      obtain ⟨_, argRead, quotedArgumentEq⟩ := argIH ρ arg.type arg.value
        (arg.rename_type ρ).symm (arg.rename_value ρ).symm
      cases quotedArgumentEq
      exact ⟨_, .app fnRead argRead, rfl⟩
    · intro _ _ _ _ ih _ ρ source same
      cases source <;> simp [Neutral.rename] at same
      obtain ⟨_, read, quotedPairEq⟩ := ih ρ _ same
      cases quotedPairEq
      exact ⟨_, .car read, rfl⟩
    · intro _ _ _ _ ih _ ρ source same
      cases source <;> simp [Neutral.rename] at same
      obtain ⟨_, read, quotedPairEq⟩ := ih ρ _ same
      cases quotedPairEq
      exact ⟨_, .cdr read, rfl⟩
    · intro _ _ _ _ _ _ _ _ _ level _ _ _ _ targetIH motiveIH baseIH stepIH _ ρ source same
      cases source <;> simp [Neutral.rename] at same
      rename_i target motive base step originalLevel
      obtain ⟨targetEq, motiveEq, baseEq, stepEq, levelEq⟩ := same
      cases targetEq
      cases motiveEq
      cases baseEq
      cases stepEq
      cases levelEq
      obtain ⟨_, targetRead, quotedTargetEq⟩ := targetIH ρ target rfl
      cases quotedTargetEq
      obtain ⟨_, motiveRead, quotedMotiveEq⟩ := motiveIH ρ motive.type motive.value
        (motive.rename_type ρ).symm (motive.rename_value ρ).symm
      cases quotedMotiveEq
      obtain ⟨_, baseRead, quotedBaseEq⟩ := baseIH ρ base.type base.value
        (base.rename_type ρ).symm (base.rename_value ρ).symm
      cases quotedBaseEq
      obtain ⟨_, stepRead, quotedStepEq⟩ := stepIH ρ step.type step.value
        (step.rename_type ρ).symm (step.rename_value ρ).symm
      cases quotedStepEq
      exact ⟨_, .indNat level targetRead motiveRead baseRead stepRead, rfl⟩
    · intro _ _ _ _ _ _ _ level _ _ _ proofIH motiveIH baseIH _ ρ source same
      cases source <;> simp [Neutral.rename] at same
      rename_i proof motive base originalLevel
      obtain ⟨proofEq, motiveEq, baseEq, levelEq⟩ := same
      cases proofEq
      cases motiveEq
      cases baseEq
      cases levelEq
      obtain ⟨_, proofRead, quotedProofEq⟩ := proofIH ρ proof rfl
      cases quotedProofEq
      obtain ⟨_, motiveRead, quotedMotiveEq⟩ := motiveIH ρ motive.type motive.value
        (motive.rename_type ρ).symm (motive.rename_value ρ).symm
      cases quotedMotiveEq
      obtain ⟨_, baseRead, quotedBaseEq⟩ := baseIH ρ base.type base.value
        (base.rename_type ρ).symm (base.rename_value ρ).symm
      cases quotedBaseEq
      exact ⟨_, .replace level proofRead motiveRead baseRead, rfl⟩
    · intro _ _ _ _ _ level _ _ targetIH typeIH _ ρ source same
      cases source <;> simp [Neutral.rename] at same
      rename_i target type originalLevel
      obtain ⟨targetEq, resultTypeEq, levelEq⟩ := same
      cases targetEq
      cases resultTypeEq
      cases levelEq
      obtain ⟨_, targetRead, quotedTargetEq⟩ := targetIH ρ target rfl
      cases quotedTargetEq
      obtain ⟨_, typeRead, quotedTypeEq⟩ := typeIH ρ type.type type.value
        (type.rename_type ρ).symm (type.rename_value ρ).symm
      cases quotedTypeEq
      exact ⟨_, .indAbsurd level targetRead typeRead, rfl⟩
  ))


private theorem reflectType {type : Value m} (read : ReadsType type term) : ReflectType type term := by
  reflect_readback ReadsType.rec read

private theorem reflectTerm {type value : Value m} (read : ReadsTerm type value term) :
    ReflectTerm type value term := by
  reflect_readback ReadsTerm.rec read

private theorem reflectNeutral {head : Neutral m} (read : ReadsNeutral head term) : ReflectNeutral head term := by
  reflect_readback ReadsNeutral.rec read

theorem ReadsType.beforeRename {type : Value n} (ρ : Renaming n m)
    (read : ReadsType (type.rename ρ) term) :
    ∃ original, ReadsType type original ∧ original.rename ρ = term :=
  reflectType read ρ type rfl

theorem ReadsTerm.beforeRename {type value : Value n} (ρ : Renaming n m)
    (read : ReadsTerm (type.rename ρ) (value.rename ρ) term) :
    ∃ original, ReadsTerm type value original ∧ original.rename ρ = term :=
  reflectTerm read ρ type value rfl rfl

theorem ReadsNeutral.beforeRename {head : Neutral n} (ρ : Renaming n m)
    (read : ReadsNeutral (head.rename ρ) term) :
    ∃ original, ReadsNeutral head original ∧ original.rename ρ = term :=
  reflectNeutral read ρ head rfl

end Tartlet.Semantics
