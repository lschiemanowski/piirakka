import Tartlet.Semantics.ContextInterpretation
import Tartlet.Semantics.Conversion

/-!
# Bidirectional typing and elaboration

`Synthesizes Γ e t A` means `e` elaborates to `t` and synthesizes the
semantic type `A`. `Checks Γ e A t` means `e` checks at the supplied
semantic type `A` and elaborates to `t`. `FormsType Γ e t A i` records
that the type expression `e` elaborates to `t`, denotes `A`, and has
universe `U_i`. `FormsFamily Γ M A t F i` gives the elaboration `t` and
value `F` of the motive `M` over domain `A` with codomain universe `U_i`.
The type environment supplies declared types, and the value environment
supplies the values used to evaluate elaborated terms.

The constructors state the spec's rules as propositions. Their named proof
arguments are the premises. The conclusion records both the typing result
and the elaborated syntax used by evaluation.

Spec references use the labels in `docs/language-spec.tex`,
relative to the project root.
-/

namespace Tartlet.Semantics

mutual
  /-- Synthesize an evaluated type and an elaborated term for an expression. -/
  -- ANCHOR: Synthesizes
  inductive Synthesizes : {n : Nat} →
      SemanticContext n → Expr n → Term n → Value n → Prop where
  -- ANCHOR_END: Synthesizes
    /-- If the declaration for `x` has type `A`, then `Γ ⊢ x ⇒ A`.
        The conclusion reads the declared semantic type from the type
        environment and retains the same variable index. See `rule-var`. -/
    -- ANCHOR: Synthesizes.var
    | var (index : Fin n) :
        Synthesizes context (.var index) (.var index)
          (context.types.lookup index)
    -- ANCHOR_END: Synthesizes.var
    /-- `Γ ⊢ U_i ⇒ U_(i+1)`. Elaboration retains the written `U_i`, and the
        synthesized type is the universe at level `i + 1`. See `rule-universe`. -/
    | universe (level : Nat) : Synthesizes context (.universe level) (.universe level) (.universe (level + 1))
    /-- `Γ ⊢ Nat ⇒ U0` is the primitive rule for the natural number type.
        The elaborated term is `Nat`. See `rule-primitive`. -/
    | nat : Synthesizes context .nat .nat (.universe 0)
    /-- `Γ ⊢ Atom ⇒ U0` is the primitive rule for the type of quoted symbols.
        The elaborated term is `Atom`. See `rule-primitive`. -/
    | atom : Synthesizes context .atom .atom (.universe 0)
    /-- `Γ ⊢ Trivial ⇒ U0` is the primitive rule for the unit type.
        The elaborated term is `Trivial`. See `rule-primitive`. -/
    | trivial : Synthesizes context .trivial .trivial (.universe 0)
    /-- `Γ ⊢ Absurd ⇒ U0` is the primitive rule for the empty type.
        The elaborated term is `Absurd`. See `rule-primitive`. -/
    | absurd : Synthesizes context .absurd .absurd (.universe 0)
    /-- If `Γ ⊢ A type_i` and `Γ ⊢ t ⇐ A`, then `Γ ⊢ (t : A) ⇒ A`.
        `annotationForms` gives the elaboration and semantic value of `A`.
        `bodyChecks` elaborates `t` at that value. The conclusion retains
        the annotation and synthesizes its semantic type. See `rule-ann`. -/
    -- ANCHOR: Synthesizes.ann
    | ann
        (annotationForms :
          FormsType context annotation annotationTerm annotationType level)
        (bodyChecks : Checks context body annotationType bodyTerm) :
        Synthesizes context (.the annotation body)
          (.the annotationTerm bodyTerm) annotationType
    -- ANCHOR_END: Synthesizes.ann
    /-- If `Γ ⊢ A type_i` and `Γ,x:A ⊢ B type_j`, then
        `Γ ⊢ Π(x : A). B ⇒ U_(max(i,j))`. `domainForms` yields the
        evaluated domain used to reflect the new binder. `codomainForms`
        forms `B` in that extended context. See `rule-pi`. -/
    | pi
        (domainForms : FormsType context domain domainTerm domainValue domainLevel)
        (codomainForms : FormsType (context.bind domainValue)
          codomain codomainTerm codomainValue codomainLevel) :
        Synthesizes context (.pi domain codomain) (.pi domainTerm codomainTerm)
          (.universe (max domainLevel codomainLevel))
    /-- If `Γ ⊢ f ⇒ Π(x : A). B` and `Γ ⊢ a ⇐ A`, then `Γ ⊢ f a ⇒ B(a)`.
        `argumentEval` gives the value of the checked argument, and
        `codomainAtArgument` applies the codomain closure to that value.
        Its result is the synthesized type of the application. See `rule-app`. -/
    -- ANCHOR: Synthesizes.app
    | app
        (functionSynth :
          Synthesizes context function functionTerm (.pi domain codomain))
        (argumentChecks : Checks context argument domain argumentTerm)
        (argumentEval : Evaluates context.values argumentTerm argumentValue)
        (codomainAtArgument :
          AppliesClosure codomain argumentValue resultType) :
        Synthesizes context (.app function argument)
          (.app functionTerm argumentTerm) resultType
    -- ANCHOR_END: Synthesizes.app
    /-- If `Γ ⊢ A type_i` and `Γ,x:A ⊢ B type_j`, then
        `Γ ⊢ Σ(x : A). B ⇒ U_(max(i,j))`. The second premise forms the
        second component type with a fresh first component of the domain
        type supplied by `domainForms`. See `rule-sigma`. -/
    | sigma
        (domainForms : FormsType context domain domainTerm domainValue domainLevel)
        (codomainForms : FormsType (context.bind domainValue)
          codomain codomainTerm codomainValue codomainLevel) :
        Synthesizes context (.sigma domain codomain) (.sigma domainTerm codomainTerm)
          (.universe (max domainLevel codomainLevel))
    /-- If `Γ ⊢ p ⇒ Σ(x : A). B`, then `Γ ⊢ car p ⇒ A`. The premise
        exposes the semantic pair type, and the conclusion uses its
        domain as the result type. See `rule-car`. -/
    | car (pairSynth : Synthesizes context pair pairTerm (.sigma domain codomain)) :
        Synthesizes context (.car pair) (.car pairTerm) domain
    /-- If `Γ ⊢ p ⇒ Σ(x : A). B`, then `Γ ⊢ cdr p ⇒ B(car p)`.
        The middle premises evaluate the pair term and obtain its first
        component value. `codomainAtFirst` uses that value to compute the
        type of the second projection. See `rule-cdr`. -/
    | cdr
        (pairSynth : Synthesizes context pair pairTerm (.sigma domain codomain))
        (pairEval : Evaluates context.values pairTerm pairValue)
        (firstProjection : ProjectsFirst pairValue firstValue)
        (codomainAtFirst : AppliesClosure codomain firstValue resultType) :
        Synthesizes context (.cdr pair) (.cdr pairTerm) resultType
    /-- If `Γ ⊢ A type_i`, `Γ ⊢ a ⇐ A`, and `Γ ⊢ b ⇐ A`, then
        `Γ ⊢ (a =_A b) ⇒ U_i`. Both endpoints check against the carrier's
        semantic value, and the carrier's formation level is the level
        of the equality type's universe. See `rule-eq`. -/
    | eq
        (carrierForms : FormsType context carrier carrierTerm carrierValue level)
        (leftChecks : Checks context left carrierValue leftTerm)
        (rightChecks : Checks context right carrierValue rightTerm) :
        Synthesizes context (.eq carrier left right) (.eq carrierTerm leftTerm rightTerm) (.universe level)
    /-- If `Γ ⊢ t ⇐ Nat`, `M` is a family over `Nat` into `U_i`,
        `Γ ⊢ b ⇐ M(zero)`, and `Γ ⊢ s ⇐ Step(M)`, then
        `Γ ⊢ ind-Nat(t, M, b, s) ⇒ M(t)`. `motiveAtZero` computes the
        base type. `Step(M)` is `Π(k : Nat). Π(ih : M(k)). M(add1 k)`.
        The last two premises compute `M(t)` from the checked scrutinee's
        value. Elaboration saves the level `i` from family formation.
        See `rule-ind-nat` and `appendix-elaboration`. -/
    -- ANCHOR: Synthesizes.indNat
    | indNat
        (targetChecks : Checks context target .nat targetTerm)
        (motiveForms :
          FormsFamily context motive .nat motiveTerm motiveValue level)
        (motiveAtZero : Applies motiveValue .zero baseType)
        (baseChecks : Checks context base baseType baseTerm)
        (stepChecks :
          Checks context step (indNatStepType motiveValue) stepTerm)
        (targetEval : Evaluates context.values targetTerm targetValue)
        (motiveAtTarget : Applies motiveValue targetValue resultType) :
        Synthesizes context (.indNat target motive base step)
          (.indNat targetTerm motiveTerm baseTerm stepTerm level) resultType
    -- ANCHOR_END: Synthesizes.indNat
    /-- If `Γ ⊢ p ⇒ a =_A b`, `M` is a family over `A` into `U_i`, and
        `Γ ⊢ t ⇐ M(a)`, then `Γ ⊢ replace(p, M, t) ⇒ M(b)`. Applying the
        motive to the left endpoint supplies the base's expected type.
        Applying it to the right endpoint supplies the result type.
        Elaboration saves the level `i` of the motive's codomain universe.
        See `rule-replace` and `appendix-elaboration`. -/
    | replace
        (proofSynth : Synthesizes context proof proofTerm (.eq carrier left right))
        (motiveForms : FormsFamily context motive carrier motiveTerm motiveValue level)
        (motiveAtLeft : Applies motiveValue left baseType)
        (baseChecks : Checks context base baseType baseTerm)
        (motiveAtRight : Applies motiveValue right resultType) :
        Synthesizes context (.replace proof motive base) (.replace proofTerm motiveTerm baseTerm level)
          resultType
    /-- If `Γ ⊢ p ⇐ Absurd` and `Γ ⊢ A type_i`, then
        `Γ ⊢ ind-Absurd(p, A) ⇒ A`. `resultTypeForms` gives the semantic
        result type and the level `i` saved in the elaboration. See
        `rule-ind-absurd` and `appendix-elaboration`. -/
    | indAbsurd
        (targetChecks : Checks context target .absurd targetTerm)
        (resultTypeForms : FormsType context resultType resultTypeTerm resultTypeValue level) :
        Synthesizes context (.indAbsurd target resultType) (.indAbsurd targetTerm resultTypeTerm level)
          resultTypeValue

  /-- Check an expression against an evaluated type and produce its elaboration. -/
  -- ANCHOR: Checks
  inductive Checks : {n : Nat} →
      SemanticContext n → Expr n → Value n → Term n → Prop where
  -- ANCHOR_END: Checks
    /-- If `Γ ⊢ t ⇒ A` and `Γ ⊢ A ≡ B type`, then `Γ ⊢ t ⇐ B`.
        `typesAgree` compares the two semantic types by read-back. The
        conclusion uses the term from the synthesis premise and the
        expected type `B`. See `rule-conv` and `eq-conversion`. -/
    -- ANCHOR: Checks.conv
    | conv
        (synthesis : Synthesizes context expression term actual)
        (typesAgree : Conversion.TypesAgree actual expected) :
        Checks context expression expected term
    -- ANCHOR_END: Checks.conv
    /-- If `Γ,x:A ⊢ t ⇐ B`, then `Γ ⊢ λx. t ⇐ Π(x : A). B`.
        `codomainAtFresh` opens the weakened codomain closure at the same
        fresh neutral that `context.bind domain` makes available at slot
        `0`. The body is checked at the resulting type. See `rule-lam`. -/
    -- ANCHOR: Checks.lam
    | lam
        (codomainAtFresh :
          AppliesClosure codomain.weaken domain.freshNeutral bodyType)
        (bodyChecks : Checks (context.bind domain) body bodyType bodyTerm) :
        Checks context (.lam body) (.pi domain codomain) (.lam bodyTerm)
    -- ANCHOR_END: Checks.lam
    /-- If `Γ ⊢ a ⇐ A` and `Γ ⊢ d ⇐ B(a)`, then
        `Γ ⊢ cons(a, d) ⇐ Σ(x : A). B`. `firstEval` obtains the first
        component value. `codomainAtFirst` computes the second component's
        expected type from that value. See `rule-pair`. -/
    | cons
        (firstChecks : Checks context first domain firstTerm)
        (firstEval : Evaluates context.values firstTerm firstValue)
        (codomainAtFirst : AppliesClosure codomain firstValue secondType)
        (secondChecks : Checks context second secondType secondTerm) :
        Checks context (.cons first second) (.sigma domain codomain) (.cons firstTerm secondTerm)
    /-- `Γ ⊢ zero ⇐ Nat`. With `Nat` as the expected semantic type, the
        conclusion checks the expression and elaborates it to `zero`
        directly. See `rule-zero`. -/
    -- ANCHOR: Checks.zero
    | zero : Checks context .zero .nat .zero
    -- ANCHOR_END: Checks.zero
    /-- If `Γ ⊢ t ⇐ Nat`, then `Γ ⊢ add1 t ⇐ Nat`.
        `predecessorChecks` gives the elaboration of `t`, and the conclusion
        wraps it in `add1`. See `rule-add1`. -/
    -- ANCHOR: Checks.add1
    | add1
        (predecessorChecks : Checks context predecessor .nat predecessorTerm) :
        Checks context (.add1 predecessor) .nat (.add1 predecessorTerm)
    -- ANCHOR_END: Checks.add1
    /-- `Γ ⊢ sole ⇐ Trivial`. With `Trivial` as the expected semantic type,
        the conclusion checks the expression and elaborates it to `sole`
        directly. See `rule-sole`. -/
    | sole : Checks context .sole .trivial .sole
    /-- `Γ ⊢ quote(a) ⇐ Atom`. The expected semantic type is `Atom`, and
        elaboration keeps the same quoted symbol `a`. See `rule-quote`. -/
    | quote (symbol : String) : Checks context (.quote symbol) .atom (.quote symbol)
    /-- If `Γ ⊢ a ≡ b : A`, then `Γ ⊢ same ⇐ (a =_A b)`. The expected
        equality type supplies both endpoints, and `endpointsAgree`
        compares their read-backs at the common carrier. See `rule-same`
        and `eq-conversion`. -/
    | same (endpointsAgree : Conversion.ValuesAgree carrier left right) :
        Checks context .same (.eq carrier left right) .same

  /-- Form a type with its elaborated term, semantic value, and exact universe level. -/
  -- ANCHOR: FormsType
  inductive FormsType : {n : Nat} →
      SemanticContext n → Expr n → Term n → Value n → Nat → Prop where
  -- ANCHOR_END: FormsType
    /-- If `Γ ⊢ A ⇒ S` and `S ⇓ U_i`, then `Γ ⊢ A type_i`. Synthesis
        already returns a semantic type, so `synthesis` has result type
        `U_i` directly. `typeEval` evaluates the elaboration of `A` itself
        to the semantic type carried in the conclusion. See `rule-type`. -/
    -- ANCHOR: FormsType.type
    | type
        (synthesis : Synthesizes context expression term (.universe level))
        (typeEval : Evaluates context.values term typeValue) :
        FormsType context expression term typeValue level
    -- ANCHOR_END: FormsType.type

  /-- Form an eliminator motive with its elaboration, value, and exact codomain universe. -/
  -- ANCHOR: FormsFamily
  inductive FormsFamily : {n : Nat} → SemanticContext n →
      Expr n → Value n → Term n → Value n → Nat → Prop where
  -- ANCHOR_END: FormsFamily
    /-- If `Γ,x:A ⊢ B type_i`, then `Γ ⊢ λx. B family_i(A)`. The extended
        context supplies a fresh neutral of the domain type. The body
        formation gives the inferred level and elaborated body, which the
        conclusion uses to build the motive closure. See `rule-family-lam`. -/
    -- ANCHOR: FormsFamily.lam
    | lam
        (bodyForms :
          FormsType (context.bind domain) body bodyTerm bodyValue level) :
        FormsFamily context (.lam body) domain (.lam bodyTerm)
          (.lam (.syntax context.values bodyTerm)) level
    -- ANCHOR_END: FormsFamily.lam
    /-- If `Γ ⊢ M ⇒ Π(x : D). C`, `Γ ⊢ D ≡ A type`, and opening `C`
        at a fresh `x̂ : A` gives `U_i`, then `Γ ⊢ M family_i(A)` for a
        synthesizing motive. Direct lambdas use the preceding rule.
        `codomainAtFresh` determines the exact level, and `motiveEval`
        gives the motive value. See `rule-family-synth`. -/
    | synth
        (motiveSynth : Synthesizes context motive motiveTerm (.pi actualDomain codomain))
        (domainsAgree : Conversion.TypesAgree actualDomain domain)
        (codomainAtFresh : AppliesClosure codomain.weaken domain.freshNeutral (.universe level))
        (motiveEval : Evaluates context.values motiveTerm motiveValue) :
        FormsFamily context motive domain motiveTerm motiveValue level
end

end Tartlet.Semantics
