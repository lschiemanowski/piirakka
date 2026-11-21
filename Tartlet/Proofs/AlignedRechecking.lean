import Tartlet.Proofs.NeutralRechecking

/-!
# Rechecking under convertible binders

Reformation can rebuild dependent closures. The type of each fresh
variable and each dependent field is compared in the two contexts
before rechecking its read-back.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

theorem ReformedReadBackAt.tracking {context : SemanticContext n} {A D : Value n}
    (formed : ReformedReadBackAt context normal level A D) (tracked : TrackedContext context) :
    TrackedType context D ∧ D.Supported context.Reflected ∧ Conversion.TypesAgree A D := by
  obtain ⟨_, formation, agreement⟩ := formed
  have verified := (TypingDerivation.formation formation).verified tracked
  exact ⟨verified.output.asType, formation.evaluates.supported tracked.valueSupport, agreement⟩

theorem AlignedContexts.reformBinder {source target : SemanticContext n} {A D : Value n}
    (contexts : AlignedContexts source target) (domain : TrackedType source A)
    (reformed : ReformedReadBackAt target domainNormal i A D)
    (family : CodeFamilyOrigin source (RuntimeOrigin source) A C j)
    (replay : Closure.Reevaluates source.values C C)
    (opened : AppliesClosure C.weaken A.freshNeutral B)
    (reform : AlignedContexts (source.bind A) (target.bind D) →
      TrackedType (source.bind A) B → RuntimeOrigin (source.bind A) (.universe j) B →
      ∃ revised, ReformedReadBackAt (target.bind D) normal j B revised) :
    ∃ revised, ReformedReadBackAt (target.bind D) normal j B revised := by
  obtain ⟨targetDomain, support, agreement⟩ := reformed.tracking contexts.revised
  have comparison : DiagonalTypeComparison source target A D := contexts.compareTypes domain targetDomain agreement
  obtain ⟨body, code⟩ := family.openAtFreshAtLevel replay domain.stable domain.replay contexts.original.computed opened
  exact reform (contexts.bind domain.stable domain.replay targetDomain support comparison) body code

theorem AlignedContexts.recheckLambda {source target : SemanticContext n} {A F type : Value n}
    (contexts : AlignedContexts source target)
    (original : TrackedOperand source (.pi A C) F) (expected : TrackedType target type)
    (support : type.Supported target.Reflected)
    (comparison : DiagonalTypeComparison source target (.pi A C) type)
    (atFresh : AppliesClosure C.weaken A.freshNeutral B) (applied : Applies F.weaken A.freshNeutral value)
    (recheck : ∀ {D B'}, AlignedContexts (source.bind A) (target.bind D) →
      TrackedOperand (source.bind A) B value → TrackedType (target.bind D) B' →
      B'.Supported (target.bind D).Reflected → DiagonalTypeComparison (source.bind A) (target.bind D) B B' →
      RecheckedReadBack (target.bind D) body B B' value) :
    RecheckedReadBack target (.lam body) (.pi A C) type F := by
  have originalType : StableType source (.pi A C) := StableOperand.type original.stable
  have agrees := contexts.typesAgreeAt originalType original.typeReplay expected.replay comparison
  obtain ⟨D, E, rfl⟩ := Conversion.TypesAgree.piShape agrees
  obtain ⟨_, domain, _, _⟩ := expected.piParts
  have former : StableType source A := StableType.piDomain originalType
  have domains : DiagonalTypeComparison source target A D :=
    DiagonalTypeComparison.piDomain originalType expected.stable comparison
  have replay : Value.Reevaluates source.values A A := by
    cases original.typeReplay with
    | pi domain _ => exact domain
  have inner := contexts.bind former replay domain support.1 domains
  obtain ⟨_, opensTarget, _, targetBody, bodySupport⟩ := contexts.revised.openPiAtFresh expected support
  exact RecheckedReadBack.lambda atFresh applied opensTarget
    (recheck inner (original.openFunction contexts.original.computed atFresh applied) targetBody bodySupport
      (DiagonalTypeComparison.openPi originalType expected.stable comparison atFresh opensTarget))

theorem AlignedContexts.recheckPair {source target : SemanticContext n} {A p a b B type : Value n}
    (contexts : AlignedContexts source target)
    (original : TrackedOperand source (.sigma A C) p) (expected : TrackedType target type)
    (support : type.Supported target.Reflected)
    (comparison : DiagonalTypeComparison source target (.sigma A C) type)
    (first : ProjectsFirst p a) (fiber : AppliesClosure C a B) (second : ProjectsSecond p b)
    (recheckHead : ∀ {D}, TrackedOperand source A a → TrackedType target D → D.Supported target.Reflected →
      DiagonalTypeComparison source target A D → RecheckedReadBack target headNormal A D a)
    (recheckTail : ∀ {G}, TrackedOperand source B b → TrackedType target G → G.Supported target.Reflected →
      DiagonalTypeComparison source target B G → RecheckedReadBack target tailNormal B G b) :
    RecheckedReadBack target (.cons headNormal tailNormal) (.sigma A C) type p := by
  have originalType : StableType source (.sigma A C) := StableOperand.type original.stable
  have agrees := contexts.typesAgreeAt originalType original.typeReplay expected.replay comparison
  obtain ⟨D, E, rfl⟩ := Conversion.TypesAgree.sigmaShape agrees
  obtain ⟨_, domain, family, replay⟩ := expected.sigmaParts
  obtain ⟨oldFirst, oldSecond⟩ := original.pairFields first fiber second
  have domains : DiagonalTypeComparison source target A D :=
    DiagonalTypeComparison.sigmaDomain originalType expected.stable comparison
  obtain ⟨firstTerm, revisedFirst, checked, evaluated, agreement⟩ := recheckHead oldFirst domain support.1 domains
  have verified := (TypingDerivation.check checked).verified ⟨contexts.revised, domain, support.1⟩
  have newFirst := contexts.revised.trackCheck checked verified.comparisons domain evaluated
  have heads : DiagonalValueComparison source target A D a revisedFirst :=
    TrackedOperand.compareReadBack oldFirst newFirst contexts.original.computed contexts.revised.computed
      contexts.bindings domains agreement
  obtain ⟨_, applied⟩ := expected.applySigma newFirst contexts.revised.computed
  have tailType := family.apply replay newFirst contexts.revised.computed applied
  have tailSupport := applied.supported support.2 (evaluated.supported contexts.revised.valueSupport)
  exact RecheckedReadBack.pair first fiber second checked evaluated agreement applied
    (recheckTail oldSecond tailType tailSupport
      (DiagonalTypeComparison.sigmaFiber originalType expected.stable comparison oldFirst.stable newFirst.stable
        heads fiber applied))

theorem AlignedContexts.recheckSame {source target : SemanticContext n} {A a b B : Value n}
    (contexts : AlignedContexts source target) (original : TrackedOperand source (.eq A a b) .same)
    (expected : TrackedType target B) (types : DiagonalTypeComparison source target (.eq A a b) B) :
    RecheckedReadBack target .same (.eq A a b) B .same := by
  have agrees := contexts.typesAgreeAt (StableOperand.type original.stable) original.typeReplay expected.replay types
  have endpoints : Conversion.ValuesAgree A a b := by
    cases original.typeReplay with
    | eq carrier first last =>
      obtain ⟨candidate, _, _, related⟩ := StableOperand.reflexiveEndpoints original.stable
        contexts.original.computed contexts.original.computed carrier carrier first last
      exact candidate.reifyAtIdentity related
  obtain ⟨_, _, old, revised, compatible⟩ := agrees
  cases old with
  | eq _ oldLeft oldRight =>
    cases revised with
    | eq _ newLeft newRight =>
      obtain ⟨_, _, first, last, same⟩ := endpoints
      cases oldLeft.deterministic first
      cases oldRight.deterministic last
      have equality : Conversion.ValuesAgree _ _ _ :=
        ⟨_, _, newLeft, newRight, NormalEq.trans (NormalEq.symm compatible.2.1) (same.trans compatible.2.2)⟩
      exact ⟨.same, .same, .same equality, .same, _, _, .same, .same, NormalEq.refl _⟩
    | neutral read => cases read <;> exact False.elim compatible
    | _ => exact False.elim compatible

def RecheckedMotive (source target : SemanticContext n) (normal : Term n)
    (level : Nat) (A D F : Value n) : Prop :=
  ∃ term revised, FormsFamily target normal.eraseLevels D term revised level ∧
    DiagonalMotiveComparison source target A D F revised level

/-- Motive read-back eta-expands to a lambda. Re-form its body at the
    exact universe to recover the same level in family formation. -/
theorem AlignedContexts.recheckMotive {source target : SemanticContext n} {A D F : Value n}
    (contexts : AlignedContexts source target)
    (original : TrackedOperand source (.pi A (.constant (.universe level))) F)
    (domain : TrackedType target D) (support : D.Supported target.Reflected)
    (domains : DiagonalTypeComparison source target A D)
    (applied : Applies F.weaken A.freshNeutral code)
    (reform : AlignedContexts (source.bind A) (target.bind D) →
      TrackedOperand (source.bind A) (.universe level) code →
      ∃ revised, ReformedReadBackAt (target.bind D) body level code revised) :
    RecheckedMotive source target (.lam body) level A D F := by
  have stable : StableType source A := StableType.piDomain (StableOperand.type original.stable)
  have replay : Value.Reevaluates source.values A A := by
    cases original.typeReplay with
    | pi domain _ => exact domain
  obtain ⟨_, ⟨term, formedBody, agrees⟩⟩ := reform (contexts.bind stable replay domain support domains)
    (original.openFunction contexts.original.computed (.beta (.var 1)) applied)
  have formed := FormsFamily.lam formedBody
  have tracked := ((TypingDerivation.motive formed).verified ⟨contexts.revised, domain, support⟩).output
  obtain ⟨_, _, lhs, rhs, same⟩ := agrees
  have values : DiagonalValueComparison source target (.pi A (.constant (.universe level)))
      (.pi D (.constant (.universe level))) F (.lam (.syntax target.values term)) :=
    TrackedOperand.compareReadBack original tracked contexts.original.computed contexts.revised.computed
      contexts.bindings (DiagonalTypeComparison.motiveType domains level)
      ⟨_, _, .lam (.beta (.var 1)) applied (.universe level lhs),
        .lam (.beta (.var 1)) (.beta formedBody.evaluates) (.universe level rhs), NormalEq.lam same⟩
  exact ⟨_, _, formed, DiagonalMotiveComparison.of_values values⟩

end Tartlet.Proofs
