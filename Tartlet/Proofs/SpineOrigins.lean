import Tartlet.Proofs.SpineComparison

/-!
# The origins of saved operands

A neutral origin identifies the exact type and computation used when
the evaluator builds a blocked value. Each saved operand has an
interpretation at its saved type. These certificates let read-back
comparison follow a spine through substitution.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

inductive SpineOrigin (context : SemanticContext n) : Value n → Neutral n → Prop where
  | var (reflected : context.values.lookup slot = .neutral (context.types.lookup slot) (.var slot)) :
      SpineOrigin context (context.types.lookup slot) (.var slot)
  | app (head : SpineOrigin context (.pi A C) function)
      (modeled : StableOperand context (.pi A C) (.neutral (.pi A C) function))
      (argument : StableOperand context A a) (applied : AppliesClosure C a B) :
      SpineOrigin context B (.app function ⟨A, a⟩)
  | car (head : SpineOrigin context (.sigma A C) pair)
      (modeled : StableOperand context (.sigma A C) (.neutral (.sigma A C) pair)) :
      SpineOrigin context A (.car pair)
  | cdr (head : SpineOrigin context (.sigma A C) pair)
      (modeled : StableOperand context (.sigma A C) (.neutral (.sigma A C) pair))
      (applied : AppliesClosure C (.neutral A (.car pair)) B) :
      SpineOrigin context B (.cdr pair)
  | indAbsurd (headOrigin : SpineOrigin context .absurd head)
      (target : StableOperand context .absurd (.neutral .absurd head))
      (code : StableOperand context (.universe level) A) :
      SpineOrigin context A (.indAbsurd head ⟨.universe level, A⟩ level)
  | indNat (head : SpineOrigin context .nat number)
      (modeled : StableOperand context .nat (.neutral .nat number))
      (motive : StableOperand context (.pi .nat (.constant (.universe level))) F)
      (base : StableOperand context Z b)
      (step : StableOperand context (indNatStepType F) s)
      (atZero : Applies F .zero Z) (atTarget : Applies F (.neutral .nat number) A) :
      SpineOrigin context A (.indNat number ⟨.pi .nat (.constant (.universe level)), F⟩
        ⟨Z, b⟩ ⟨indNatStepType F, s⟩ level)
  | replace (head : SpineOrigin context (.eq A left right) proof)
      (modeled : StableOperand context (.eq A left right) (.neutral (.eq A left right) proof))
      (motive : StableOperand context (.pi A (.constant (.universe level))) F)
      (base : StableOperand context Z b)
      (atLeft : Applies F left Z) (atRight : Applies F right B) :
      SpineOrigin context B (.replace proof ⟨.pi A (.constant (.universe level)), F⟩ ⟨Z, b⟩ level)

/-- Matching neutral read-backs replay to related inhabitants when their
    saved heads and operands have typing origins. Empty-type elimination
    uses agreement of its result types and ignores differences between
    its two impossible targets. -/
theorem _root_.Tartlet.Semantics.ReadsNeutral.comparesWithOrigins {source target : SemanticContext n}
    {A B : Value n} (left : ReadsNeutral p lhs) (right : ReadsNeutral q rhs)
    (first : SpineOrigin source A p) (second : SpineOrigin target B q)
    (bindings : BindingComparison source target) (same : NormalEq lhs rhs)
    (quoted : QuotedComparisons (.neutral source left) (.neutral target right)) :
    DiagonalValueComparison source target A B (.neutral A p) (.neutral B q) :=
  match left with
  | .var slot => by
    cases right with
    | var slot' =>
      have equal : slot = slot' := same
      cases equal
      cases first with
      | var reflected =>
        cases second with
        | var reflected' =>
          exact DiagonalValueComparison.variable reflected (bindings slot reflected reflected')
    | _ => exact False.elim same
  | .app head arg => by
    cases right with
    | app head' arg' =>
      cases first with
      | app origin model operand applied =>
        cases second with
        | app origin' model' operand' applied' =>
          have parts : NormalEq _ _ ∧ NormalEq _ _ := same
          have functions : DiagonalValueComparison source target _ _ _ _ :=
            head.comparesWithOrigins head' origin origin' bindings parts.1
              (quoted.forChildren (.appHead (head := head) (arg := arg))
                (.appHead (head := head') (arg := arg')))
          have domainTypes : DiagonalTypeComparison source target _ _ :=
            DiagonalTypeComparison.piDomain model.type model'.type
              (DiagonalValueComparison.types model model' functions)
          have arguments : DiagonalValueComparison source target _ _ _ _ :=
            arg.compares arg' parts.2 operand operand' domainTypes bindings
              (quoted.forChildren (.appOperand (head := head) (arg := arg))
                (.appOperand (head := head') (arg := arg')))
          exact DiagonalValueComparison.app model model' operand operand' functions arguments applied applied'
            (.neutral applied) (.neutral applied')
    | _ => exact False.elim same
  | .car head => by
    cases right with
    | car head' =>
      cases first with
      | car origin modeled =>
        cases second with
        | car origin' modeled' =>
          exact DiagonalValueComparison.car modeled modeled'
            (head.comparesWithOrigins head' origin origin' bindings same
              (quoted.forChildren (.carHead (head := head)) (.carHead (head := head')))) .neutral .neutral
    | _ => exact False.elim same
  | .cdr head => by
    cases right with
    | cdr head' =>
      cases first with
      | cdr origin modeled applied =>
        cases second with
        | cdr origin' modeled' applied' =>
          exact DiagonalValueComparison.cdr modeled modeled'
            (head.comparesWithOrigins head' origin origin' bindings same
              (quoted.forChildren (.cdrHead (head := head)) (.cdrHead (head := head')))) .neutral .neutral
            applied applied' (.neutral applied) (.neutral applied')
    | _ => exact False.elim same
  | .indAbsurd i head code => by
    cases right with
    | indAbsurd j head' code' =>
      cases first with
      | indAbsurd _ subject modeled =>
        cases second with
        | indAbsurd _ subject' modeled' =>
          have parts : NormalEq (.the .absurd _) (.the .absurd _) ∧ NormalEq _ _ := same
          have codes := quoted.forChildren (.absurdOperand (level := i) (head := head) (code := code))
            (.absurdOperand (level := j) (head := head') (code := code'))
          cases code with
          | «universe» _ result =>
            cases code' with
            | «universe» _ result' =>
              exact DiagonalValueComparison.indAbsurd subject subject'
                (result.compares result' parts.2 modeled.code modeled'.code bindings
                  (codes.forChildren (.universeCode (i := i) (A := result)) (.universeCode (i := j) (A := result'))))
            | neutral impossible _ => exact impossible.elim
          | neutral impossible _ => exact impossible.elim
    | _ => exact False.elim same
  | .indNat i head motive base step => by
    cases right with
    | indNat j head' motive' base' step' =>
      cases first with
      | indNat origin modeled mStable bStable sStable zeroType resultType =>
        cases second with
        | indNat origin' modeled' mStable' bStable' sStable' zeroType' resultType' =>
          have parts : NormalEq _ _ ∧ NormalEq _ _ ∧ NormalEq _ _ ∧ NormalEq _ _ := same
          have subjects : DiagonalValueComparison source target .nat .nat _ _ :=
            head.comparesWithOrigins head' origin origin' bindings parts.1
              (quoted.forChildren
                (.inductionHead (level := i) (head := head) (motive := motive) (base := base) (step := step))
                (.inductionHead (level := j) (head := head') (motive := motive') (base := base') (step := step')))
          have natTypes : DiagonalTypeComparison source target .nat .nat :=
            DiagonalValueComparison.types StableOperand.zero StableOperand.zero DiagonalValueComparison.zero
          have motives : DiagonalMotiveComparison source target .nat .nat _ _ (max i j) :=
            motive.comparesMotives motive' mStable mStable' natTypes parts.2.1 bindings
              (quoted.forChildren
                (.inductionMotive (level := i) (head := head) (motive := motive) (base := base) (step := step))
                (.inductionMotive (level := j) (head := head') (motive := motive') (base := base') (step := step')))
          have baseTypes : DiagonalTypeComparison source target _ _ :=
            DiagonalMotiveComparison.fiber StableOperand.zero StableOperand.zero mStable mStable'
              DiagonalValueComparison.zero motives zeroType zeroType'
          have bases : DiagonalValueComparison source target _ _ _ _ :=
            base.compares base' parts.2.2.1 bStable bStable' baseTypes bindings
              (quoted.forChildren
                (.inductionBase (level := i) (head := head) (motive := motive) (base := base) (step := step))
                (.inductionBase (level := j) (head := head') (motive := motive') (base := base') (step := step')))
          have stepTypes : DiagonalTypeComparison source target _ _ :=
            DiagonalMotiveComparison.stepType mStable mStable' motives
          have steps : DiagonalValueComparison source target _ _ _ _ :=
            step.compares step' parts.2.2.2 sStable sStable' stepTypes bindings
              (quoted.forChildren
                (.inductionStep (level := i) (head := head) (motive := motive) (base := base) (step := step))
                (.inductionStep (level := j) (head := head') (motive := motive') (base := base') (step := step')))
          exact DiagonalValueComparison.indNat modeled modeled' mStable mStable' bStable bStable' sStable sStable'
            subjects motives bases steps zeroType zeroType' resultType resultType'
            (.neutral zeroType resultType) (.neutral zeroType' resultType')
    | _ => exact False.elim same
  | .replace i head motive base => by
    cases right with
    | replace j head' motive' base' =>
      cases first with
      | replace origin modeled mStable bStable start finish =>
        cases second with
        | replace origin' modeled' mStable' bStable' start' finish' =>
          have parts : NormalEq _ _ ∧ NormalEq _ _ ∧ NormalEq _ _ := same
          have subjects : DiagonalValueComparison source target _ _ _ _ :=
            head.comparesWithOrigins head' origin origin' bindings parts.1
              (quoted.forChildren (.transportHead (level := i) (head := head) (motive := motive) (base := base))
                (.transportHead (level := j) (head := head') (motive := motive') (base := base')))
          have equalityTypes : DiagonalTypeComparison source target _ _ :=
            DiagonalValueComparison.types modeled modeled' subjects
          have carrierTypes : DiagonalTypeComparison source target _ _ :=
            DiagonalTypeComparison.equalityCarrier modeled.type modeled'.type equalityTypes
          have motives : DiagonalMotiveComparison source target _ _ _ _ (max i j) :=
            motive.comparesMotives motive' mStable mStable' carrierTypes parts.2.1 bindings
              (quoted.forChildren (.transportMotive (level := i) (head := head) (motive := motive) (base := base))
                (.transportMotive (level := j) (head := head') (motive := motive') (base := base')))
          have initial : DiagonalValueComparison source target _ _ _ _ :=
            DiagonalTypeComparison.equalityLeft modeled.type modeled'.type equalityTypes
          have baseTypes : DiagonalTypeComparison source target _ _ :=
            DiagonalMotiveComparison.fiber (StableType.equalityLeft modeled.type) (StableType.equalityLeft modeled'.type)
              mStable mStable'
              initial motives start start'
          have bases : DiagonalValueComparison source target _ _ _ _ :=
            base.compares base' parts.2.2 bStable bStable' baseTypes bindings
              (quoted.forChildren (.transportBase (level := i) (head := head) (motive := motive) (base := base))
                (.transportBase (level := j) (head := head') (motive := motive') (base := base')))
          exact DiagonalValueComparison.replace modeled modeled' mStable mStable' bStable bStable'
            subjects motives bases start start' finish finish' (.neutral start finish) (.neutral start' finish')
    | _ => exact False.elim same
termination_by structural left

/-- Extending a context shifts the head and every saved operand together.
    This applies both when a reflected binding and when a definition is
    added to the context. -/
theorem SpineOrigin.weakenAcross {source : SemanticContext n} {extended : SemanticContext (n + 1)}
    {A extraType : Value n} {extraValue : Value (n + 1)} {head : Neutral n}
    (origin : SpineOrigin source A head)
    (types : extended.types = source.types.weaken.extend extraType.weaken)
    (values : extended.values = source.values.weaken.extend extraValue) :
    SpineOrigin extended A.weaken (head.rename Fin.succ) :=
  match origin with
  | .var (slot := slot) reflected => by
    have lookupType : extended.types.lookup slot.succ = (source.types.lookup slot).weaken := by
      simp only [types, Environment.lookup, Fin.cases_succ, Environment.weaken, Environment.lookup_rename,
        Value.weaken]
    rw [← lookupType]
    apply SpineOrigin.var
    simp only [values, lookupType, Environment.lookup, Fin.cases_succ, Environment.weaken, Environment.lookup_rename]
    rw [reflected]
    rfl
  | .app prior modeled argument applied =>
    .app (prior.weakenAcross types values) (modeled.weakenAcross types values) (argument.weakenAcross types values)
      (Applies.rename applied Fin.succ)
  | .car prior modeled => .car (prior.weakenAcross types values) (modeled.weakenAcross types values)
  | .cdr prior modeled applied =>
    .cdr (prior.weakenAcross types values) (modeled.weakenAcross types values) (Applies.rename applied Fin.succ)
  | .indAbsurd prior target code =>
    .indAbsurd (prior.weakenAcross types values) (target.weakenAcross types values) (code.weakenAcross types values)
  | .indNat prior modeled motive base step atZero atTarget =>
    .indNat (prior.weakenAcross types values) (modeled.weakenAcross types values)
      (motive.weakenAcross types values) (base.weakenAcross types values) (step.weakenAcross types values)
      (atZero.rename Fin.succ) (atTarget.rename Fin.succ)
  | .replace prior modeled motive base atLeft atRight =>
    .replace (prior.weakenAcross types values) (modeled.weakenAcross types values)
      (motive.weakenAcross types values) (base.weakenAcross types values) (atLeft.rename Fin.succ) (atRight.rename Fin.succ)
termination_by structural origin

end Tartlet.Proofs
