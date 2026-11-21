import Tartlet.Proofs.Computability
import Tartlet.Proofs.Conversion

/-!
# Checker termination from semantic computability

The checker recurses on the source expression. A recursive call at the
same expression goes from checking or formation to synthesis. Evaluation,
closure application, and read-back are the remaining sources of partiality.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics Tartlet.Implementation

private theorem finishes_of_returns {computation : Computation α} {value : α}
    (returned : computation.Returns value) : computation.Finishes :=
  ⟨.ok value, returned⟩

theorem pure_finishes (value : α) : (pure value : Computation α).Finishes :=
  ⟨.ok value, rfl⟩

theorem throw_finishes (rejection : Rejection) : (throw rejection : Computation α).Finishes :=
  ⟨.error rejection, rfl⟩

theorem bind_finishes {computation : Computation α} {next : α → Computation β}
    (finished : computation.Finishes)
    (continues : ∀ value, computation.Returns value → (next value).Finishes) :
    (computation >>= next).Finishes := by
  obtain ⟨result, run⟩ := finished
  cases result with
  | ok value =>
    have returned : computation.Returns value := run
    rw [Computation.bind_of_returns returned]
    exact continues value returned
  | error reason =>
    refine ⟨.error reason, ?_⟩
    change computation.run.bind (ExceptT.bindCont next) = some (.error reason)
    rw [run]
    rfl

theorem projectFirst_finishes (pair : Value n) : (projectFirst pair).Finishes := by
  unfold projectFirst
  split <;> first | apply pure_finishes | apply throw_finishes

theorem compareTypes_finishes (leftRead : ReadsType left leftTerm) (rightRead : ReadsType right rightTerm) :
    (compareTypes left right).Finishes := by
  unfold compareTypes
  rw [Computation.bind_of_returns (readType_complete leftRead),
    Computation.bind_of_returns (readType_complete rightRead)]
  split <;> first | apply pure_finishes | apply throw_finishes

theorem compareValues_finishes (leftRead : ReadsTerm type left leftTerm)
    (rightRead : ReadsTerm type right rightTerm) :
    (compareValues type left right).Finishes := by
  unfold compareValues
  rw [Computation.bind_of_returns (readTerm_complete leftRead),
    Computation.bind_of_returns (readTerm_complete rightRead)]
  split <;> first | apply pure_finishes | apply throw_finishes

private theorem formedValid {context : SemanticContext n} {formed : FormationResult n}
    (returned : (formType context expression).Returns formed) : ValidType context formed.value :=
  .formed (formType_sound (term := formed.term) (level := formed.level) returned)

private theorem natValid (context : SemanticContext n) : ValidType context .nat :=
  .formed (.type .nat .nat)

private theorem absurdValid (context : SemanticContext n) : ValidType context .absurd :=
  .formed (.type .absurd .absurd)

private theorem freshDenotes {context : SemanticContext n} (domain : Value n) :
    Denotes (context.bind domain) domain.weaken domain.freshNeutral :=
  .synthesized (.var 0) (.var 0)

/-- A Pi type can be opened using a fresh variable at a convertible domain.
    This is the probe used by synthesized motive formation. -/
private theorem openPiAtConvertible
    (computable : TypedComputability)
    {context : SemanticContext n} (wf : context.WellFormed)
    (valid : ValidType context (.pi actualDomain codomain)) (expectedValid : ValidType context domain)
    (domainsAgree : Conversion.TypesAgree actualDomain domain) :
    ∃ result, AppliesClosure codomain.weaken domain.freshNeutral result := by
  have piValid : ValidType (context.bind domain) (.pi actualDomain.weaken codomain.weaken) :=
    .weakenBind expectedValid valid
  have probe : Denotes (context.bind domain) actualDomain.weaken domain.freshNeutral :=
    .checked (.conv (.var 0) (domainsAgree.symm.rename Fin.succ)) (.var 0)
  exact computable.piApplication (.bind wf expectedValid) piValid probe

private theorem openPiAtFresh
    (dependent : DependentTypeValidity) (computable : TypedComputability)
    {context : SemanticContext n} (wf : context.WellFormed)
    (valid : ValidType context (.pi domain codomain)) :
    ∃ result, AppliesClosure codomain.weaken domain.freshNeutral result ∧
      ValidType (context.bind domain) result := by
  have domainValid := dependent.piDomain wf valid
  have wf' := SemanticContext.WellFormed.bind wf domainValid
  have piValid : ValidType (context.bind domain) (.pi domain.weaken codomain.weaken) :=
    .weakenBind domainValid valid
  obtain ⟨result, applied⟩ := computable.piApplication wf' piValid (freshDenotes domain)
  exact ⟨result, applied, dependent.piFiber wf' piValid (freshDenotes domain) applied⟩

mutual
  private theorem synthFinishes (dependent : DependentTypeValidity) (computable : TypedComputability)
      (context : SemanticContext n) (expression : Expr n) (wf : context.WellFormed) :
      (synth context expression).Finishes := by
    cases h : expression <;> unfold synth
    all_goals try solve | apply pure_finishes | apply throw_finishes
    case the type body =>
      refine bind_finishes (formTypeFinishes dependent computable context type wf) fun formed returned => ?_
      have valid := formedValid returned
      exact bind_finishes (checkFinishes dependent computable context body formed.value wf valid)
        fun _ _ => pure_finishes _
    case pi domain codomain =>
      refine bind_finishes (formTypeFinishes dependent computable context domain wf) fun formed returned => ?_
      have valid := formedValid returned
      exact bind_finishes (formTypeFinishes dependent computable (context.bind formed.value) codomain (.bind wf valid))
        fun _ _ => pure_finishes _
    case sigma domain codomain =>
      refine bind_finishes (formTypeFinishes dependent computable context domain wf) fun formed returned => ?_
      have valid := formedValid returned
      exact bind_finishes (formTypeFinishes dependent computable (context.bind formed.value) codomain (.bind wf valid))
        fun _ _ => pure_finishes _
    case app function argument =>
      refine bind_finishes (synthFinishes dependent computable context function wf) ?_
      rintro ⟨functionTerm, functionType⟩ returned
      dsimp only
      split
      next domain codomain =>
        have functionTyping := synth_sound returned
        have functionValid := synthesisTypeValidity_of_dependent dependent wf functionTyping
        have domainValid := dependent.piDomain wf functionValid
        refine bind_finishes (checkFinishes dependent computable context argument domain wf domainValid)
          fun argumentTerm checked => ?_
        have argumentTyping := check_sound checked
        obtain ⟨value, evaluated⟩ := computable.evaluates wf domainValid (.inl argumentTyping)
        obtain ⟨_, applied⟩ := computable.piApplication wf functionValid (.checked argumentTyping evaluated)
        rw [Computation.bind_of_returns (eval_complete evaluated),
          Computation.bind_of_returns (applyClosure_complete applied)]
        exact pure_finishes _
      next => exact throw_finishes _
    case car pair =>
      refine bind_finishes (synthFinishes dependent computable context pair wf) ?_
      rintro ⟨pairTerm, pairType⟩ _
      dsimp only
      split <;> first | apply pure_finishes | apply throw_finishes
    case cdr pair =>
      refine bind_finishes (synthFinishes dependent computable context pair wf) ?_
      rintro ⟨pairTerm, pairType⟩ returned
      dsimp only
      split
      next domain codomain =>
        have pairTyping := synth_sound returned
        have pairValid := synthesisTypeValidity_of_dependent dependent wf pairTyping
        obtain ⟨value, evaluated⟩ := computable.evaluates wf pairValid (.inr pairTyping)
        rw [Computation.bind_of_returns (eval_complete evaluated)]
        refine bind_finishes (projectFirst_finishes value) fun first projected => ?_
        have firstDenotes : Denotes context domain first :=
          .synthesized (.car pairTyping) (.car evaluated (projectFirst_sound projected))
        obtain ⟨_, applied⟩ := computable.sigmaApplication wf pairValid firstDenotes
        rw [Computation.bind_of_returns (applyClosure_complete applied)]
        exact pure_finishes _
      next => exact throw_finishes _
    case eq carrier left right =>
      refine bind_finishes (formTypeFinishes dependent computable context carrier wf) fun formed returned => ?_
      have valid := formedValid returned
      refine bind_finishes (checkFinishes dependent computable context left formed.value wf valid) fun _ _ => ?_
      exact bind_finishes (checkFinishes dependent computable context right formed.value wf valid)
        fun _ _ => pure_finishes _
    case indNat _ target motive base step =>
      have validNat := natValid context
      refine bind_finishes (checkFinishes dependent computable context target .nat wf validNat)
        fun targetTerm targetReturned => ?_
      refine bind_finishes (formFamilyFinishes dependent computable context motive .nat wf validNat) ?_
      rintro ⟨motiveTerm, motiveValue, motiveLevel⟩ motiveReturned
      have family := formFamily_sound motiveReturned
      have zeroDenotes : Denotes context .nat .zero := .checked .zero .zero
      obtain ⟨baseType, atZero⟩ := computable.familyApplication wf validNat family zeroDenotes
      rw [Computation.bind_of_returns (applyValue_complete atZero)]
      have baseValid := validFamilyFiber_of_rigidDomain validNat .nat family zeroDenotes atZero
      refine bind_finishes (checkFinishes dependent computable context base baseType wf baseValid) fun _ _ => ?_
      have stepValid := validIndNatStep family
      refine bind_finishes (checkFinishes dependent computable context step (indNatStepType motiveValue) wf stepValid)
        fun _ _ => ?_
      have targetTyping := check_sound targetReturned
      obtain ⟨targetValue, evaluated⟩ := computable.evaluates wf validNat (.inl targetTyping)
      obtain ⟨_, atTarget⟩ := computable.familyApplication wf validNat family (.checked targetTyping evaluated)
      rw [Computation.bind_of_returns (eval_complete evaluated), Computation.bind_of_returns (applyValue_complete atTarget)]
      exact pure_finishes _
    case replace _ proof motive base =>
      refine bind_finishes (synthFinishes dependent computable context proof wf) ?_
      rintro ⟨proofTerm, proofType⟩ proofReturned
      dsimp only
      split
      next carrier left right =>
        have validEquality := synthesisTypeValidity_of_dependent dependent wf (synth_sound proofReturned)
        have validCarrier := dependent.equalityCarrier wf validEquality
        refine bind_finishes (formFamilyFinishes dependent computable context motive carrier wf validCarrier) ?_
        rintro ⟨motiveTerm, motiveValue, motiveLevel⟩ motiveReturned
        have family := formFamily_sound motiveReturned
        have leftDenotes := dependent.equalityLeft wf validEquality
        obtain ⟨baseType, atLeft⟩ := computable.familyApplication wf validCarrier family leftDenotes
        rw [Computation.bind_of_returns (applyValue_complete atLeft)]
        have baseValid := dependent.familyFiber wf validCarrier family leftDenotes atLeft
        refine bind_finishes (checkFinishes dependent computable context base baseType wf baseValid) fun _ _ => ?_
        obtain ⟨_, atRight⟩ := computable.familyApplication wf validCarrier family (dependent.equalityRight wf validEquality)
        rw [Computation.bind_of_returns (applyValue_complete atRight)]
        exact pure_finishes _
      next => exact throw_finishes _
    case indAbsurd _ target resultType =>
      refine bind_finishes (checkFinishes dependent computable context target .absurd wf (absurdValid context))
        fun _ _ => ?_
      exact bind_finishes (formTypeFinishes dependent computable context resultType wf) fun _ _ => pure_finishes _
  termination_by sizeOf expression * 2
  decreasing_by all_goals (try subst_vars); simp_wf <;> omega

  private theorem checkFinishes (dependent : DependentTypeValidity) (computable : TypedComputability)
      (context : SemanticContext n) (expression : Expr n) (expected : Value n)
      (wf : context.WellFormed) (valid : ValidType context expected) :
      (check context expression expected).Finishes := by
    cases h : expression <;> unfold check
    case lam body =>
      split
      next domain codomain =>
        obtain ⟨bodyType, applied, bodyValid⟩ := openPiAtFresh dependent computable wf valid
        rw [Computation.bind_of_returns (applyClosure_complete applied)]
        refine bind_finishes (checkFinishes dependent computable (context.bind domain) body bodyType
          (.bind wf (dependent.piDomain wf valid)) bodyValid) fun _ _ => pure_finishes _
      next => exact throw_finishes _
    case cons first second =>
      split
      next domain codomain =>
        have domainValid := dependent.sigmaDomain wf valid
        refine bind_finishes (checkFinishes dependent computable context first domain wf domainValid)
          fun firstTerm firstReturned => ?_
        have firstTyping := check_sound firstReturned
        obtain ⟨firstValue, evaluated⟩ := computable.evaluates wf domainValid (.inl firstTyping)
        have firstDenotes := Denotes.checked firstTyping evaluated
        obtain ⟨secondType, applied⟩ := computable.sigmaApplication wf valid firstDenotes
        rw [Computation.bind_of_returns (eval_complete evaluated),
          Computation.bind_of_returns (applyClosure_complete applied)]
        refine bind_finishes (checkFinishes dependent computable context second secondType wf
          (dependent.sigmaFiber wf valid firstDenotes applied)) fun _ _ => pure_finishes _
      next => exact throw_finishes _
    case zero => split <;> first | apply pure_finishes | apply throw_finishes
    case add1 predecessor =>
      split
      next =>
        exact bind_finishes (checkFinishes dependent computable context predecessor .nat wf (natValid context))
          fun _ _ => pure_finishes _
      next => exact throw_finishes _
    case sole => split <;> first | apply pure_finishes | apply throw_finishes
    case quote => split <;> first | apply pure_finishes | apply throw_finishes
    case same =>
      split
      next carrier left right =>
        have carrierValid := dependent.equalityCarrier wf valid
        obtain ⟨_, leftRead⟩ := computable.readsTerm wf carrierValid (dependent.equalityLeft wf valid)
        obtain ⟨_, rightRead⟩ := computable.readsTerm wf carrierValid (dependent.equalityRight wf valid)
        exact bind_finishes (compareValues_finishes leftRead rightRead) fun _ _ => pure_finishes _
      next => exact throw_finishes _
    all_goals
      refine bind_finishes (synthFinishes dependent computable context _ wf) ?_
      rintro ⟨actualTerm, actualType⟩ returned
      have actualValid := synthesisTypeValidity_of_dependent dependent wf (synth_sound returned)
      obtain ⟨_, actualRead⟩ := computable.readsType wf actualValid
      obtain ⟨_, expectedRead⟩ := computable.readsType wf valid
      exact bind_finishes (compareTypes_finishes actualRead expectedRead) fun _ _ => pure_finishes _
  termination_by sizeOf expression * 2 + 1
  decreasing_by all_goals (try subst_vars); simp_wf <;> omega

  private theorem formTypeFinishes (dependent : DependentTypeValidity) (computable : TypedComputability)
      (context : SemanticContext n) (expression : Expr n) (wf : context.WellFormed) :
      (formType context expression).Finishes := by
    unfold formType
    refine bind_finishes (synthFinishes dependent computable context expression wf) ?_
    rintro ⟨term, type⟩ returned
    dsimp only
    split
    next level =>
      have typing := synth_sound returned
      have valid := synthesisTypeValidity_of_dependent dependent wf typing
      obtain ⟨_, evaluated⟩ := computable.evaluates wf valid (.inr typing)
      rw [Computation.bind_of_returns (eval_complete evaluated)]
      exact pure_finishes _
    next => exact throw_finishes _
  termination_by sizeOf expression * 2 + 1
  decreasing_by all_goals (try subst_vars); simp_wf <;> omega

  private theorem formFamilyFinishes (dependent : DependentTypeValidity) (computable : TypedComputability)
      (context : SemanticContext n) (expression : Expr n) (domain : Value n)
      (wf : context.WellFormed) (valid : ValidType context domain) :
      (formFamily context expression domain).Finishes := by
    cases h : expression <;> unfold formFamily
    case lam body =>
      exact bind_finishes (formTypeFinishes dependent computable (context.bind domain) body (.bind wf valid))
        fun _ _ => pure_finishes _
    all_goals
      refine bind_finishes (synthFinishes dependent computable context _ wf) ?_
      rintro ⟨term, type⟩ returned
      dsimp only
      split
      next actualDomain codomain =>
        have typing := synth_sound returned
        have piValid := synthesisTypeValidity_of_dependent dependent wf typing
        obtain ⟨_, actualRead⟩ := computable.readsType wf (dependent.piDomain wf piValid)
        obtain ⟨_, expectedRead⟩ := computable.readsType wf valid
        refine bind_finishes (compareTypes_finishes actualRead expectedRead) fun resultUnit compared => ?_
        cases resultUnit
        have agree := compareTypes_sound compared
        obtain ⟨result, applied⟩ := openPiAtConvertible computable wf piValid valid agree
        rw [Computation.bind_of_returns (applyClosure_complete applied)]
        split
        next level =>
          obtain ⟨_, evaluated⟩ := computable.evaluates wf piValid (.inr typing)
          rw [Computation.bind_of_returns (eval_complete evaluated)]
          exact pure_finishes _
        next => exact throw_finishes _
      next => exact throw_finishes _
  termination_by sizeOf expression * 2 + 1
  decreasing_by all_goals (try subst_vars); simp_wf <;> omega
end

/-- Computability of the typed semantic operations yields termination even
    on source expressions whose checking eventually returns a rejection. -/
theorem checkerTermination_of_typedComputability
    (dependent : DependentTypeValidity) (computable : TypedComputability) : CheckerTermination :=
  ⟨fun {_} {context} expression wf => synthFinishes dependent computable context expression wf,
    fun {_} {context} expression {expected} wf valid =>
      checkFinishes dependent computable context expression expected wf valid,
    fun {_} {context} expression wf => formTypeFinishes dependent computable context expression wf,
    fun {_} {context} expression {domain} wf valid =>
      formFamilyFinishes dependent computable context expression domain wf valid⟩

end Tartlet.Proofs
