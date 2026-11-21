import Tartlet.Proofs.AlignedRechecking

/-!
# Rechecking blocked dependent eliminators

The rechecked motive computes the expected type for the rechecked
base and the result type at the rechecked scrutinee. Induction also
compares the two step types built from the motives.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

private theorem RecheckedReadBack.compared {source target : SemanticContext n} {A B a : Value n}
    (rechecked : RecheckedReadBack target normal A B a) (contexts : AlignedContexts source target)
    (original : TrackedOperand source A a) (expected : TrackedType target B)
    (support : B.Supported target.Reflected) (types : DiagonalTypeComparison source target A B) :
    ∃ term b, Checks target normal.eraseLevels B term ∧ Evaluates target.values term b ∧
      TrackedOperand target B b ∧ DiagonalValueComparison source target A B a b := by
  obtain ⟨term, b, typed, evaluated, agreement⟩ := rechecked
  have verified := (TypingDerivation.check typed).verified ⟨contexts.revised, expected, support⟩
  have tracked := contexts.revised.trackCheck typed verified.comparisons expected evaluated
  exact ⟨term, b, typed, evaluated, tracked,
    TrackedOperand.compareReadBack original tracked contexts.original.computed contexts.revised.computed
      contexts.bindings types agreement⟩

theorem RecheckedNeutral.indNat {source target : SemanticContext n} {F Z A b s : Value n}
    (contexts : AlignedContexts source target)
    (number : TrackedOperand source .nat (.neutral .nat head))
    (motive : TrackedOperand source (.pi .nat (.constant (.universe level))) F)
    (base : TrackedOperand source Z b) (step : TrackedOperand source (indNatStepType F) s)
    (atZero : Applies F .zero Z) (atNumber : Applies F (.neutral .nat head) A)
    (rechecked : RecheckedNeutral source target targetNormal .nat head)
    (reformed : RecheckedMotive source target motiveNormal level .nat .nat F)
    (recheckBase : ∀ {D}, TrackedType target D → D.Supported target.Reflected →
      DiagonalTypeComparison source target Z D → RecheckedReadBack target baseNormal Z D b)
    (recheckStep : ∀ {D}, TrackedType target D → D.Supported target.Reflected →
      DiagonalTypeComparison source target (indNatStepType F) D →
      RecheckedReadBack target stepNormal (indNatStepType F) D s) :
    RecheckedNeutral source target (.indNat targetNormal motiveNormal baseNormal stepNormal level) A
      (.indNat head ⟨.pi .nat (.constant (.universe level)), F⟩ ⟨Z, b⟩ ⟨indNatStepType F, s⟩ level) := by
  obtain ⟨targetTerm, inferred, _, targetSynth, targetRun, numbers⟩ := rechecked
  have revisedNumber := contexts.revised.trackSynthesized targetSynth targetRun
  have numberTypes : DiagonalTypeComparison source target .nat inferred :=
    DiagonalValueComparison.types number.stable revisedNumber.stable numbers
  cases RigidType.nat.eq_of_agrees
    (contexts.typesAgreeAt TrackedType.nat.stable .nat revisedNumber.typeReplay numberTypes)
  have targetChecks := Checks.conv targetSynth (Conversion.TypesAgree.refl .nat)
  obtain ⟨motiveTerm, G, formed, motives⟩ := reformed
  have revisedMotive := ((TypingDerivation.motive formed).verified ⟨contexts.revised, TrackedType.nat, trivial⟩).output
  obtain ⟨D, revisedAtZero⟩ := TrackedOperand.motiveApplies revisedMotive TrackedOperand.zero contexts.revised.computed
  have motiveSupport := formed.supportedValue contexts.revised.valueSupport
  have baseSupport := revisedAtZero.supported motiveSupport (show (Value.zero : Value n).Supported target.Reflected from trivial)
  have baseType := (TrackedOperand.applyAsMotive revisedMotive TrackedOperand.zero contexts.revised.computed revisedAtZero).asType
  have baseTypes : DiagonalTypeComparison source target Z D :=
    DiagonalMotiveComparison.fiber StableOperand.zero StableOperand.zero motive.stable revisedMotive.stable
      DiagonalValueComparison.zero motives atZero revisedAtZero
  obtain ⟨baseTerm, _, baseChecks, baseRun, revisedBase, bases⟩ :=
    (recheckBase baseType baseSupport baseTypes).compared contexts base baseType baseSupport baseTypes
  have stepType := TrackedOperand.inductionStepType revisedMotive
  have stepSupport : (indNatStepType G).Supported target.Reflected := ⟨trivial, trivial, motiveSupport⟩
  have stepTypes : DiagonalTypeComparison source target (indNatStepType F) (indNatStepType G) :=
    DiagonalMotiveComparison.stepType motive.stable revisedMotive.stable motives
  obtain ⟨stepTerm, _, stepChecks, stepRun, revisedStep, steps⟩ :=
    (recheckStep stepType stepSupport stepTypes).compared contexts step stepType stepSupport stepTypes
  obtain ⟨_, revisedAtNumber⟩ := TrackedOperand.motiveApplies revisedMotive revisedNumber contexts.revised.computed
  exact ⟨.indNat targetTerm motiveTerm baseTerm stepTerm level, _, _,
    .indNat targetChecks formed revisedAtZero baseChecks stepChecks targetRun revisedAtNumber,
    .indNat level targetRun formed.evaluates baseRun stepRun (.neutral revisedAtZero revisedAtNumber),
    DiagonalValueComparison.indNat number.stable revisedNumber.stable motive.stable revisedMotive.stable
      base.stable revisedBase.stable step.stable revisedStep.stable numbers motives bases steps
      atZero revisedAtZero atNumber revisedAtNumber (.neutral atZero atNumber) (.neutral revisedAtZero revisedAtNumber)⟩

private theorem Conversion.TypesAgree.eqShape {A B : Value n}
    (agreement : Conversion.TypesAgree (.eq A a b) B) : ∃ D c d, B = .eq D c d := by
  obtain ⟨_, _, left, right, same⟩ := agreement
  cases left with
  | eq _ _ _ =>
    cases right with
    | eq => exact ⟨_, _, _, rfl⟩
    | neutral read => cases read <;> exact False.elim same
    | _ => exact False.elim same

theorem RecheckedNeutral.replace {source target : SemanticContext n} {A a b F Z v B : Value n}
    (contexts : AlignedContexts source target)
    (proof : TrackedOperand source (.eq A a b) (.neutral (.eq A a b) head))
    (motive : TrackedOperand source (.pi A (.constant (.universe level))) F)
    (base : TrackedOperand source Z v) (atLeft : Applies F a Z) (atRight : Applies F b B)
    (rechecked : RecheckedNeutral source target proofNormal (.eq A a b) head)
    (reformMotive : ∀ {D}, TrackedType target D → D.Supported target.Reflected →
      DiagonalTypeComparison source target A D → RecheckedMotive source target motiveNormal level A D F)
    (recheckBase : ∀ {D}, TrackedType target D → D.Supported target.Reflected →
      DiagonalTypeComparison source target Z D → RecheckedReadBack target baseNormal Z D v) :
    RecheckedNeutral source target (.replace proofNormal motiveNormal baseNormal level) B
      (.replace head ⟨.pi A (.constant (.universe level)), F⟩ ⟨Z, v⟩ level) := by
  obtain ⟨proofTerm, inferred, _, proofSynth, proofRun, proofs⟩ := rechecked
  have revisedProof := contexts.revised.trackSynthesized proofSynth proofRun
  have originalType : StableType source (.eq A a b) := StableOperand.type proof.stable
  have types : DiagonalTypeComparison source target (.eq A a b) inferred :=
    DiagonalValueComparison.types proof.stable revisedProof.stable proofs
  have agrees := contexts.typesAgreeAt originalType proof.typeReplay revisedProof.typeReplay types
  obtain ⟨D, c, _, rfl⟩ := Conversion.TypesAgree.eqShape agrees
  have proofType := ((TypingDerivation.synth proofSynth).verified contexts.revised).output
  obtain ⟨domain, revisedLeft, revisedRight⟩ := TrackedType.equalityParts proofType
  have support := proofSynth.supportedType contexts.revised.typeSupport contexts.revised.valueSupport
  have domains : DiagonalTypeComparison source target A D :=
    DiagonalTypeComparison.equalityCarrier originalType proofType.stable types
  obtain ⟨motiveTerm, _, formed, motives⟩ := reformMotive domain support.1 domains
  have revisedMotive := ((TypingDerivation.motive formed).verified ⟨contexts.revised, domain, support.1⟩).output
  obtain ⟨expectedBase, revisedAtLeft⟩ := TrackedOperand.motiveApplies revisedMotive revisedLeft contexts.revised.computed
  obtain ⟨_, revisedAtRight⟩ := TrackedOperand.motiveApplies revisedMotive revisedRight contexts.revised.computed
  have firsts : DiagonalValueComparison source target A D a c :=
    DiagonalTypeComparison.equalityLeft originalType proofType.stable types
  have baseTypes : DiagonalTypeComparison source target Z expectedBase :=
    DiagonalMotiveComparison.fiber (StableType.equalityLeft originalType) revisedLeft.stable motive.stable revisedMotive.stable
      firsts motives atLeft revisedAtLeft
  have baseType := (TrackedOperand.applyAsMotive revisedMotive revisedLeft contexts.revised.computed revisedAtLeft).asType
  have baseSupport := revisedAtLeft.supported (formed.supportedValue contexts.revised.valueSupport) support.2.1
  obtain ⟨baseTerm, _, baseChecks, baseRun, revisedBase, bases⟩ :=
    (recheckBase baseType baseSupport baseTypes).compared contexts base baseType baseSupport baseTypes
  exact ⟨.replace proofTerm motiveTerm baseTerm level, _, _,
    .replace proofSynth formed revisedAtLeft baseChecks revisedAtRight,
    .replace level proofRun formed.evaluates baseRun (.neutral revisedAtLeft revisedAtRight),
    DiagonalValueComparison.replace proof.stable revisedProof.stable motive.stable revisedMotive.stable
      base.stable revisedBase.stable proofs motives bases atLeft revisedAtLeft atRight revisedAtRight
      (.neutral atLeft atRight) (.neutral revisedAtLeft revisedAtRight)⟩

end Tartlet.Proofs
