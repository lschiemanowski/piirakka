import Tartlet.Proofs.ContextCorrectness
import Tartlet.Proofs.Termination

/-!
# Termination in well-formed contexts

Each recursive checker call runs in the original context. A successful
premise can be tracked in the representative to obtain evaluation,
read-back, or a dependent application. Those computations transfer
back to the original, and rejection branches finish directly.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics Tartlet.Implementation

private theorem ReindexedContexts.formedResult {source target : SemanticContext n} {formed : FormationResult n}
    (contexts : ReindexedContexts source target id) (tracked : TrackedContext target)
    (returned : (Tartlet.Implementation.formType source expression).Returns formed) :
    ∃ B, ReindexedValue n formed.value B ∧ TrackedType target B ∧ B.Supported target.Reflected := by
  obtain ⟨_, typed, layout⟩ := contexts.formType
    (formType_sound (term := formed.term) (level := formed.level) returned)
  exact ⟨_, layout, ((TypingDerivation.formation typed).verified tracked).output.asType,
    typed.evaluates.supported tracked.valueSupport⟩

private theorem ReindexedContexts.formedMotive {source target : SemanticContext n} {A B F : Value n}
    (contexts : ReindexedContexts source target id) (tracked : TrackedContext target)
    (family : FormsFamily source expression A term F level) (layout : ReindexedValue n A B)
    (domain : TrackedType target B) (support : B.Supported target.Reflected) :
    ∃ G, ReindexedValue n F G ∧ TrackedOperand target (.pi B (.constant (.universe level))) G ∧
      G.Supported target.Reflected := by
  obtain ⟨_, formed, layouts⟩ := contexts.formFamily family layout
  exact ⟨_, layouts, ((TypingDerivation.motive formed).verified ⟨tracked, domain, support⟩).output,
    formed.supportedValue tracked.valueSupport⟩

private theorem ReindexedContexts.evaluateChecked {source target : SemanticContext n} {A B : Value n}
    (contexts : ReindexedContexts source target id) (tracked : TrackedContext target)
    (typed : Checks source expression A term) (layout : ReindexedValue n A B)
    (type : TrackedType target B) (support : B.Supported target.Reflected) :
    ∃ a b, Evaluates source.values term a ∧ ReindexedValue n a b ∧ TrackedOperand target B b ∧
      b.Supported target.Reflected := by
  obtain ⟨_, run, operand⟩ := tracked.evalCheck type support (contexts.check typed layout)
  obtain ⟨_, evaluated, values⟩ := contexts.symm.eval run
  exact ⟨_, _, evaluated, values.symm, operand, run.supported tracked.valueSupport⟩

private theorem TrackedType.readsRepresented {target : SemanticContext n} {A B : Value n}
    (tracked : TrackedType target B) (layout : ReindexedValue n A B) (computed : ContextComputation target) :
    ∃ term, ReadsType A term := by
  obtain ⟨_, read⟩ := tracked.readsType computed
  exact ⟨_, read.reindexLexical layout.symm⟩

private theorem TrackedOperand.readsRepresented {target : SemanticContext n} {A B a b : Value n}
    (tracked : TrackedOperand target B b) (types : ReindexedValue n A B) (values : ReindexedValue n a b)
    (computed : ContextComputation target) : ∃ term, ReadsTerm A a term := by
  obtain ⟨_, read⟩ := tracked.readsTerm computed
  exact ⟨_, read.reindexLexical types.symm values.symm⟩

mutual
  theorem ReindexedContexts.synthFinishes (source target : SemanticContext n) (expression : Expr n)
      (contexts : ReindexedContexts source target id) (tracked : TrackedContext target) :
      (synth source expression).Finishes := by
    cases h : expression <;> unfold synth
    all_goals try solve | apply pure_finishes | apply throw_finishes
    case the annotation body =>
      refine bind_finishes (ReindexedContexts.formTypeFinishes source target annotation contexts tracked) fun formed returned => ?_
      obtain ⟨_, layout, expected, support⟩ := contexts.formedResult tracked returned
      exact bind_finishes
        (ReindexedContexts.checkFinishes source target body formed.value _ contexts tracked layout expected support)
        fun _ _ => pure_finishes _
    case pi domain codomain =>
      refine bind_finishes (ReindexedContexts.formTypeFinishes source target domain contexts tracked) fun formed returned => ?_
      obtain ⟨_, layout, expected, support⟩ := contexts.formedResult tracked returned
      exact bind_finishes
        (ReindexedContexts.formTypeFinishes (source.bind formed.value) _ codomain
          (contexts.bindAtId layout) (tracked.bind expected support)) fun _ _ => pure_finishes _
    case sigma domain codomain =>
      refine bind_finishes (ReindexedContexts.formTypeFinishes source target domain contexts tracked) fun formed returned => ?_
      obtain ⟨_, layout, expected, support⟩ := contexts.formedResult tracked returned
      exact bind_finishes
        (ReindexedContexts.formTypeFinishes (source.bind formed.value) _ codomain
          (contexts.bindAtId layout) (tracked.bind expected support)) fun _ _ => pure_finishes _
    case app function argument =>
      refine bind_finishes (ReindexedContexts.synthFinishes source target function contexts tracked) ?_
      rintro ⟨functionTerm, functionType⟩ returned
      dsimp only
      split
      next domain codomain =>
        obtain ⟨_, fn, layout⟩ := contexts.synthesize (synth_sound returned)
        cases layout with
        | pi domains families =>
          have type := ((TypingDerivation.synth fn).verified tracked).output
          obtain ⟨_, domainType, _, _⟩ := type.piParts
          have support := (fn.supportedType tracked.typeSupport tracked.valueSupport).1
          refine bind_finishes
            (ReindexedContexts.checkFinishes source target argument domain _ contexts tracked domains domainType support)
            fun _ checked => ?_
          obtain ⟨_, _, evaluated, arguments, arg, _⟩ :=
            contexts.evaluateChecked tracked (check_sound checked) domains domainType support
          obtain ⟨_, opened⟩ := type.applyPi arg tracked.computed
          obtain ⟨_, applied, _⟩ := opened.reindexLexical families.symm arguments.symm
          rw [Computation.bind_of_returns (eval_complete evaluated),
            Computation.bind_of_returns (applyClosure_complete applied)]
          exact pure_finishes _
      next => exact throw_finishes _
    case car pair =>
      refine bind_finishes (ReindexedContexts.synthFinishes source target pair contexts tracked) ?_
      rintro ⟨pairTerm, pairType⟩ _
      dsimp only
      split <;> first | apply pure_finishes | apply throw_finishes
    case cdr pair =>
      refine bind_finishes (ReindexedContexts.synthFinishes source target pair contexts tracked) ?_
      rintro ⟨pairTerm, pairType⟩ returned
      dsimp only
      split
      next domain codomain =>
        obtain ⟨_, typing, layouts⟩ := contexts.synthesize (synth_sound returned)
        cases layouts with
        | sigma _ families =>
          have type := ((TypingDerivation.synth typing).verified tracked).output
          obtain ⟨_, revised, operand⟩ := tracked.evalSynth typing
          obtain ⟨value, evaluated, layouts⟩ := contexts.symm.eval revised
          rw [Computation.bind_of_returns (eval_complete evaluated)]
          refine bind_finishes (projectFirst_finishes value) fun _ projected => ?_
          obtain ⟨_, first, firsts⟩ := (projectFirst_sound projected).reindexLexical layouts.symm
          obtain ⟨_, opened⟩ := type.applySigma (operand.projectFirst first) tracked.computed
          obtain ⟨_, applied, _⟩ := opened.reindexLexical families.symm firsts.symm
          rw [Computation.bind_of_returns (applyClosure_complete applied)]
          exact pure_finishes _
      next => exact throw_finishes _
    case eq carrier left right =>
      refine bind_finishes (ReindexedContexts.formTypeFinishes source target carrier contexts tracked) fun formed returned => ?_
      obtain ⟨_, layout, expected, support⟩ := contexts.formedResult tracked returned
      refine bind_finishes
        (ReindexedContexts.checkFinishes source target left formed.value _ contexts tracked layout expected support) fun _ _ => ?_
      exact bind_finishes
        (ReindexedContexts.checkFinishes source target right formed.value _ contexts tracked layout expected support)
        fun _ _ => pure_finishes _
    case indNat _ number motive base step =>
      refine bind_finishes
        (ReindexedContexts.checkFinishes source target number .nat .nat contexts tracked .nat TrackedType.nat trivial)
        fun _ numberReturned => ?_
      refine bind_finishes
        (ReindexedContexts.formFamilyFinishes source target motive .nat .nat contexts tracked .nat TrackedType.nat trivial) ?_
      rintro ⟨motiveTerm, motiveValue, motiveLevel⟩ motiveReturned
      obtain ⟨G, layouts, motiveRep, motiveSupport⟩ :=
        contexts.formedMotive tracked (formFamily_sound motiveReturned) .nat TrackedType.nat trivial
      obtain ⟨_, reprZero⟩ := motiveRep.motiveApplies TrackedOperand.zero tracked.computed
      obtain ⟨baseType, originalZero, bases⟩ := reprZero.reindexLexical layouts.symm .zero
      rw [Computation.bind_of_returns (applyValue_complete originalZero)]
      have baseRep := (motiveRep.applyAsMotive TrackedOperand.zero tracked.computed reprZero).asType
      refine bind_finishes (ReindexedContexts.checkFinishes source target base baseType _ contexts tracked
        bases.symm baseRep (reprZero.supported motiveSupport trivial)) fun _ _ => ?_
      refine bind_finishes (ReindexedContexts.checkFinishes source target step (indNatStepType motiveValue) _ contexts tracked
        layouts.indNatStepType motiveRep.inductionStepType ⟨trivial, trivial, motiveSupport⟩) fun _ _ => ?_
      obtain ⟨_, _, evaluated, numbers, operand, _⟩ :=
        contexts.evaluateChecked tracked (check_sound numberReturned) .nat TrackedType.nat trivial
      obtain ⟨_, reprNumber⟩ := motiveRep.motiveApplies operand tracked.computed
      obtain ⟨_, originalNumber, _⟩ := reprNumber.reindexLexical layouts.symm numbers.symm
      rw [Computation.bind_of_returns (eval_complete evaluated), Computation.bind_of_returns (applyValue_complete originalNumber)]
      exact pure_finishes _
    case replace _ proof motive base =>
      refine bind_finishes (ReindexedContexts.synthFinishes source target proof contexts tracked) ?_
      rintro ⟨proofTerm, proofType⟩ proofReturned
      dsimp only
      split
      next carrier left right =>
        obtain ⟨_, typing, layouts⟩ := contexts.synthesize (synth_sound proofReturned)
        cases layouts with
        | eq carriers firsts lasts =>
          have type := ((TypingDerivation.synth typing).verified tracked).output
          obtain ⟨carrierType, initial, final⟩ := type.equalityParts
          have support := typing.supportedType tracked.typeSupport tracked.valueSupport
          refine bind_finishes (ReindexedContexts.formFamilyFinishes source target motive carrier _ contexts tracked
            carriers carrierType support.1) ?_
          rintro ⟨motiveTerm, motiveValue, motiveLevel⟩ motiveReturned
          obtain ⟨_, motives, motiveRep, motiveSupport⟩ :=
            contexts.formedMotive tracked (formFamily_sound motiveReturned) carriers carrierType support.1
          obtain ⟨_, reprLeft⟩ := motiveRep.motiveApplies initial tracked.computed
          obtain ⟨baseType, originalLeft, bases⟩ := reprLeft.reindexLexical motives.symm firsts.symm
          rw [Computation.bind_of_returns (applyValue_complete originalLeft)]
          have baseRep := (motiveRep.applyAsMotive initial tracked.computed reprLeft).asType
          refine bind_finishes (ReindexedContexts.checkFinishes source target base baseType _ contexts tracked
            bases.symm baseRep (reprLeft.supported motiveSupport support.2.1)) fun _ _ => ?_
          obtain ⟨_, reprRight⟩ := motiveRep.motiveApplies final tracked.computed
          obtain ⟨_, originalRight, _⟩ := reprRight.reindexLexical motives.symm lasts.symm
          rw [Computation.bind_of_returns (applyValue_complete originalRight)]
          exact pure_finishes _
      next => exact throw_finishes _
    case indAbsurd _ proof resultType =>
      refine bind_finishes
        (ReindexedContexts.checkFinishes source target proof .absurd .absurd contexts tracked .absurd TrackedType.absurd trivial)
        fun _ _ => ?_
      exact bind_finishes (ReindexedContexts.formTypeFinishes source target resultType contexts tracked) fun _ _ => pure_finishes _
  termination_by sizeOf expression * 2
  decreasing_by all_goals (try subst_vars); simp_wf <;> omega

  theorem ReindexedContexts.checkFinishes (source target : SemanticContext n) (expression : Expr n)
      (expected revised : Value n) (contexts : ReindexedContexts source target id) (tracked : TrackedContext target)
      (layout : ReindexedValue n expected revised) (type : TrackedType target revised)
      (support : revised.Supported target.Reflected) : (Tartlet.Implementation.check source expression expected).Finishes := by
    cases h : expression <;> unfold Tartlet.Implementation.check
    case lam body =>
      split
      next domain codomain =>
        cases layout with
        | pi domains families =>
          obtain ⟨_, opened, inner, bodyType, bodySupport⟩ := tracked.openPiAtFresh type support
          obtain ⟨_, applied, types⟩ := opened.reindexLexical (families.symm.rename Fin.succ) domains.symm.fresh
          change AppliesClosure codomain.weaken domain.freshNeutral _ at applied
          rw [Computation.bind_of_returns (applyClosure_complete applied)]
          exact bind_finishes (ReindexedContexts.checkFinishes (source.bind domain) _ body _ _
            (contexts.bindAtId domains) inner types.symm bodyType bodySupport) fun _ _ => pure_finishes _
      next => exact throw_finishes _
    case cons first second =>
      split
      next domain codomain =>
        cases layout with
        | sigma domains families =>
          obtain ⟨_, domainType, family, replay⟩ := type.sigmaParts
          refine bind_finishes (ReindexedContexts.checkFinishes source target first domain _ contexts tracked
            domains domainType support.1) fun _ firstReturned => ?_
          obtain ⟨_, _, evaluated, values, firstRep, firstSupported⟩ :=
            contexts.evaluateChecked tracked (check_sound firstReturned) domains domainType support.1
          obtain ⟨_, opened⟩ := type.applySigma firstRep tracked.computed
          obtain ⟨secondType, applied, related⟩ := opened.reindexLexical families.symm values.symm
          rw [Computation.bind_of_returns (eval_complete evaluated), Computation.bind_of_returns (applyClosure_complete applied)]
          exact bind_finishes (ReindexedContexts.checkFinishes source target second secondType _ contexts tracked
            related.symm (family.apply replay firstRep tracked.computed opened)
            (opened.supported support.2 firstSupported)) fun _ _ => pure_finishes _
      next => exact throw_finishes _
    case zero => split <;> first | apply pure_finishes | apply throw_finishes
    case add1 predecessor =>
      split
      next =>
        exact bind_finishes (ReindexedContexts.checkFinishes source target predecessor .nat .nat contexts tracked
          .nat TrackedType.nat trivial) fun _ _ => pure_finishes _
      next => exact throw_finishes _
    case sole => split <;> first | apply pure_finishes | apply throw_finishes
    case quote => split <;> first | apply pure_finishes | apply throw_finishes
    case same =>
      split
      next carrier left right =>
        cases layout with
        | eq carriers firsts lasts =>
          obtain ⟨_, first, last⟩ := type.equalityParts
          obtain ⟨_, leftRead⟩ := first.readsRepresented carriers firsts tracked.computed
          obtain ⟨_, rightRead⟩ := last.readsRepresented carriers lasts tracked.computed
          exact bind_finishes (compareValues_finishes leftRead rightRead) fun _ _ => pure_finishes _
      next => exact throw_finishes _
    all_goals
      refine bind_finishes (ReindexedContexts.synthFinishes source target _ contexts tracked) ?_
      rintro ⟨actualTerm, actualType⟩ returned
      obtain ⟨_, typed, inferred⟩ := contexts.synthesize (synth_sound returned)
      have actual := ((TypingDerivation.synth typed).verified tracked).output
      obtain ⟨_, actualRead⟩ := actual.readsRepresented inferred tracked.computed
      obtain ⟨_, expectedRead⟩ := type.readsRepresented layout tracked.computed
      exact bind_finishes (compareTypes_finishes actualRead expectedRead) fun _ _ => pure_finishes _
  termination_by sizeOf expression * 2 + 1
  decreasing_by all_goals (try subst_vars); simp_wf <;> omega

  theorem ReindexedContexts.formTypeFinishes (source target : SemanticContext n) (expression : Expr n)
      (contexts : ReindexedContexts source target id) (tracked : TrackedContext target) :
      (Tartlet.Implementation.formType source expression).Finishes := by
    unfold Tartlet.Implementation.formType
    refine bind_finishes (ReindexedContexts.synthFinishes source target expression contexts tracked) ?_
    rintro ⟨term, type⟩ returned
    dsimp only
    split
    next =>
      obtain ⟨_, typed, _⟩ := contexts.synthesize (synth_sound returned)
      obtain ⟨_, known, _⟩ := tracked.evalSynth typed
      obtain ⟨_, evaluated, _⟩ := contexts.symm.eval known
      rw [Computation.bind_of_returns (eval_complete evaluated)]
      exact pure_finishes _
    next => exact throw_finishes _
  termination_by sizeOf expression * 2 + 1
  decreasing_by all_goals (try subst_vars); simp_wf <;> omega

  theorem ReindexedContexts.formFamilyFinishes (source target : SemanticContext n) (expression : Expr n)
      (domain revised : Value n) (contexts : ReindexedContexts source target id) (tracked : TrackedContext target)
      (layout : ReindexedValue n domain revised) (type : TrackedType target revised)
      (support : revised.Supported target.Reflected) : (Tartlet.Implementation.formFamily source expression domain).Finishes := by
    cases h : expression <;> unfold Tartlet.Implementation.formFamily
    case lam body =>
      exact bind_finishes (ReindexedContexts.formTypeFinishes (source.bind domain) _ body
        (contexts.bindAtId layout) (tracked.bind type support)) fun _ _ => pure_finishes _
    all_goals
      refine bind_finishes (ReindexedContexts.synthFinishes source target _ contexts tracked) ?_
      rintro ⟨term, synthesized⟩ returned
      dsimp only
      split
      next actualDomain codomain =>
        obtain ⟨_, typed, actualLayout⟩ := contexts.synthesize (synth_sound returned)
        cases actualLayout with
        | pi domains families =>
          have function := ((TypingDerivation.synth typed).verified tracked).output
          obtain ⟨_, actual, _, _⟩ := function.piParts
          obtain ⟨_, actualRead⟩ := actual.readsRepresented domains tracked.computed
          obtain ⟨_, expectedRead⟩ := type.readsRepresented layout tracked.computed
          refine bind_finishes (compareTypes_finishes actualRead expectedRead) fun result compared => ?_
          cases result
          have agreement := (compareTypes_sound compared).reindexLexical domains layout
          obtain ⟨_, opened⟩ := function.openPiAtConvertible type agreement tracked.computed
          obtain ⟨_, applied, _⟩ := opened.reindexLexical (families.symm.rename Fin.succ) layout.symm.fresh
          change AppliesClosure codomain.weaken domain.freshNeutral _ at applied
          rw [Computation.bind_of_returns (applyClosure_complete applied)]
          split
          next =>
            obtain ⟨_, known, _⟩ := tracked.evalSynth typed
            obtain ⟨_, evaluated, _⟩ := contexts.symm.eval known
            rw [Computation.bind_of_returns (eval_complete evaluated)]
            exact pure_finishes _
          next => exact throw_finishes _
      next => exact throw_finishes _
  termination_by sizeOf expression * 2 + 1
  decreasing_by all_goals (try subst_vars); simp_wf <;> omega
end

theorem checkerTermination : CheckerTermination where
  synthesis := by
    intro _ source expression wellFormed
    obtain ⟨target, contexts, tracked⟩ := wellFormed.represented
    exact ReindexedContexts.synthFinishes source target expression contexts tracked
  checking := by
    intro _ source expression expected wellFormed valid
    obtain ⟨target, contexts, tracked⟩ := wellFormed.represented
    obtain ⟨revised, layout, type, support⟩ := valid.represented contexts tracked
    exact ReindexedContexts.checkFinishes source target expression expected revised contexts tracked
      (by simpa only [Value.rename_id] using layout) type support
  typeFormation := by
    intro _ source expression wellFormed
    obtain ⟨target, contexts, tracked⟩ := wellFormed.represented
    exact ReindexedContexts.formTypeFinishes source target expression contexts tracked
  familyFormation := by
    intro _ source expression domain wellFormed valid
    obtain ⟨target, contexts, tracked⟩ := wellFormed.represented
    obtain ⟨revised, layout, type, support⟩ := valid.represented contexts tracked
    exact ReindexedContexts.formFamilyFinishes source target expression domain revised contexts tracked
      (by simpa only [Value.rename_id] using layout) type support

theorem normalizerFinishes {context : SemanticContext n} (wellFormed : context.WellFormed)
    (expression : Expr n) : (normalize context expression).Finishes := by
  unfold normalize
  refine bind_finishes (checkerTermination.synthesis expression wellFormed) ?_
  rintro ⟨term, type⟩ returned
  obtain ⟨output, normalized⟩ := normalizationTotal wellFormed (synth_sound returned)
  unfold normalize at normalized
  rw [Computation.bind_of_returns returned] at normalized
  exact ⟨.ok output, normalized⟩

end Tartlet.Proofs
