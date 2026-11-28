import Tartlet.Semantics.Evaluation
import Tartlet.Semantics.Weakening

/-!
# Typed read-back

The spec writes `readTerm_Γ(A, v)` for reading a value `v` back into syntax
at its semantic type `A`. In Lean, `ReadsTerm A v t` is the proposition that
the result is `t`. A constructor gives the equation's conclusion, and its
proof arguments establish any recursive read-backs used in that equation.
`ReadsType A t` expresses the spec's `readType_Γ(A)` judgment for reading
back the semantic type `A` itself. `ReadsNeutral q t` reconstructs the
blocked computation `q`, using typed read-back for its stored operands.

The type and value live in the same ambient scope `n`, and the output is a
`Term n`. Using elaborated syntax lets read-back preserve the inferred
universe levels of blocked eliminators. The typing judgments supply the
well-typed values and types assumed by the read-back equations.

Spec references use the labels in `docs/language-spec.tex`,
relative to the project root.
-/

namespace Tartlet.Semantics

/-- The final equation in `eq-read-back` reads a neutral directly at `Nat`,
    `Atom`, an equality type, or a neutral type. The other type heads select
    the rules for η-expansion, the `Absurd` annotation, or type read-back. -/
-- ANCHOR: PlainNeutralType
def PlainNeutralType (type : Value n) : Prop :=
  match type with
  | .nat | .atom | .eq .. | .neutral .. => True
  | _ => False
-- ANCHOR_END: PlainNeutralType

mutual
  /-- `ReadsType type term` reads the semantic type `type` back as `term`. -/
  -- ANCHOR: ReadsType
  inductive ReadsType : {n : Nat} → Value n → Term n → Prop where
  -- ANCHOR_END: ReadsType
    /-- `readType_Γ(Nat) = Nat` reconstructs the natural number type from
        its semantic value. See the type read-back paragraph after `eq-read-back`. -/
    | nat : ReadsType (n := n) .nat .nat
    /-- `readType_Γ(Atom) = Atom` reconstructs the type of quoted symbols from
        its semantic value. See the type read-back paragraph after `eq-read-back`. -/
    | atom : ReadsType (n := n) .atom .atom
    /-- `readType_Γ(Trivial) = Trivial` reconstructs the unit type from its
        semantic value. See the type read-back paragraph after `eq-read-back`. -/
    | trivial : ReadsType (n := n) .trivial .trivial
    /-- `readType_Γ(Absurd) = Absurd` reconstructs the empty type from its
        semantic value. See the type read-back paragraph after `eq-read-back`. -/
    | absurd : ReadsType (n := n) .absurd .absurd
    /-- `readType_Γ(U_i) = U_i` writes the universe using its original level.
        The same `level` occurs in the value and in the resulting syntax.
        See the type read-back paragraph after `eq-read-back`. -/
    | universe (level : Nat) : ReadsType (n := n) (.universe level) (.universe level)
    /-- `readType_Γ(Π(A, B)) = Π(x : readType_Γ(A)). readType_(Γ,x:A)(B(x̂))`.
        The domain is read in the original scope. `codomainAtFresh` opens the
        weakened closure `B` at the fresh neutral `x̂` of the weakened domain
        type. `codomainRead` gives the syntax of that result in the extended
        scope. See `def-read-back` and the type read-back paragraph after
        `eq-read-back`. -/
    -- ANCHOR: ReadsType.pi
    | pi
        (domainRead : ReadsType domain domainTerm)
        (codomainAtFresh :
          AppliesClosure codomain.weaken domain.freshNeutral codomainType)
        (codomainRead : ReadsType codomainType codomainTerm) :
        ReadsType (.pi domain codomain) (.pi domainTerm codomainTerm)
    -- ANCHOR_END: ReadsType.pi
    /-- `readType_Γ(Σ(A, B)) = Σ(x : readType_Γ(A)). readType_(Γ,x:A)(B(x̂))`.
        `domainRead` gives the first component type in the original scope.
        The fresh neutral `x̂` stands for the first component under the binder.
        `codomainAtFresh` and `codomainRead` give the second component type in
        that extended scope. See `def-read-back` and the type read-back
        paragraph after `eq-read-back`. -/
    | sigma
        (domainRead : ReadsType domain domainTerm)
        (codomainAtFresh : AppliesClosure codomain.weaken domain.freshNeutral codomainType)
        (codomainRead : ReadsType codomainType codomainTerm) :
        ReadsType (.sigma domain codomain) (.sigma domainTerm codomainTerm)
    /-- `readType_Γ(a =_A b)` reconstructs the equality type with carrier
        `readType_Γ(A)` and endpoints `readTerm_Γ(A, a)` and `readTerm_Γ(A, b)`.
        The two endpoint premises use the same semantic carrier. See the
        type read-back paragraph after `eq-read-back`. -/
    | eq
        (carrierRead : ReadsType carrier carrierTerm)
        (leftRead : ReadsTerm carrier left leftTerm)
        (rightRead : ReadsTerm carrier right rightTerm) :
        ReadsType (.eq carrier left right) (.eq carrierTerm leftTerm rightTerm)
    /-- `readType_Γ(neutral(U_i, q)) = readNeutral_Γ(q)`. The universe type
        of the neutral identifies it as a type value. The premise supplies
        the syntax of the blocked computation that denotes that type.
        See the type read-back paragraph after `eq-read-back`. -/
    | neutral (neutralRead : ReadsNeutral computation term) :
        ReadsType (.neutral (.universe level) computation) term

  /-- `ReadsTerm type value term` reads `value` back at `type` as `term`. -/
  -- ANCHOR: ReadsTerm
  inductive ReadsTerm : {n : Nat} → Value n → Value n → Term n → Prop where
  -- ANCHOR_END: ReadsTerm
    /-- The equation `readTerm_Γ(Nat, zero) = zero` yields the syntax `zero`
        from the zero value at `Nat`. See `eq-read-back`. -/
    -- ANCHOR: ReadsTerm.zero
    | zero : ReadsTerm (n := n) .nat .zero .zero
    -- ANCHOR_END: ReadsTerm.zero
    /-- The equation `readTerm_Γ(Nat, add1(v)) = add1(readTerm_Γ(Nat, v))`
        reads the predecessor at the same type `Nat`. The premise supplies
        the predecessor's syntax, which the conclusion wraps in `add1`.
        See `eq-read-back`. -/
    -- ANCHOR: ReadsTerm.add1
    | add1 (predecessorRead : ReadsTerm .nat predecessor predecessorTerm) :
        ReadsTerm .nat (.add1 predecessor) (.add1 predecessorTerm)
    -- ANCHOR_END: ReadsTerm.add1
    /-- The equation `readTerm_Γ(Trivial, v) = sole` sends every inhabitant of
        `Trivial` to the syntax `sole`, including a neutral variable. The
        expected type selects the rule and the conclusion is independent of
        the value's constructor. See `eq-read-back` and `eq-eta`. -/
    -- ANCHOR: ReadsTerm.sole
    | sole (value : Value n) : ReadsTerm .trivial value .sole
    -- ANCHOR_END: ReadsTerm.sole
    /-- The equation `readTerm_Γ(Atom, quote(a)) = quote(a)` gives a quoted
        atom with the same symbol as the value. See `eq-read-back`. -/
    | quote (symbol : String) : ReadsTerm (n := n) .atom (.quote symbol) (.quote symbol)
    /-- The equation `readTerm_Γ(a =_A b, same) = same` reads the reflexivity
        value at its expected equality type. The carrier `A` and endpoints
        `a` and `b` belong to that type, and the resulting syntax is `same`.
        See `eq-read-back` and `rule-same`. -/
    | same : ReadsTerm (.eq carrier left right) .same .same
    /-- The equation `readTerm_Γ(U_i, A) = readType_Γ(A)` delegates to type
        read-back when the expected type is a universe. `typeRead` supplies
        the syntax of `A`. Typing establishes that `A` inhabits `U_i`, for
        example `U1` inhabits `U2`, and the output in that example is `U1`.
        See `eq-read-back` and `rule-universe`. -/
    -- ANCHOR: ReadsTerm.universe
    | universe (level : Nat) (typeRead : ReadsType type term) :
        ReadsTerm (.universe level) type term
    -- ANCHOR_END: ReadsTerm.universe
    /-- The function equation is
        `readTerm_Γ(Π(A, B), f) = λx. readTerm_(Γ,x:A)(B(x̂), f(x̂))`.
        In the extended scope, `codomainAtFresh` and `functionAtFresh`
        apply the weakened family and function to the same fresh neutral
        `x̂`. `bodyRead` reads the resulting value at the resulting type.
        The conclusion builds a lambda for either an introduced or a neutral
        function. See `eq-read-back` and the function η rule in `eq-eta`. -/
    -- ANCHOR: ReadsTerm.lam
    | lam
        (codomainAtFresh :
          AppliesClosure codomain.weaken domain.freshNeutral bodyType)
        (functionAtFresh :
          Applies function.weaken domain.freshNeutral bodyValue)
        (bodyRead : ReadsTerm bodyType bodyValue bodyTerm) :
        ReadsTerm (.pi domain codomain) function (.lam bodyTerm)
    -- ANCHOR_END: ReadsTerm.lam
    /-- The pair equation is
        `readTerm_Γ(Σ(A, B), p) = ⟨readTerm_Γ(A, a), readTerm_Γ(B(a), cdr p)⟩`
        with `a = car p`. The projection premises give the two component
        values. `codomainAtFirst` applies `B` to the first component value
        `a`, giving the type used by `secondRead`. Both read-back premises
        supply syntax for the resulting pair, including when `p` is neutral.
        See `eq-read-back` and the pair η rule in `eq-eta`. -/
    | pair
        (firstProjection : ProjectsFirst pair firstValue)
        (codomainAtFirst : AppliesClosure codomain firstValue secondType)
        (secondProjection : ProjectsSecond pair secondValue)
        (firstRead : ReadsTerm domain firstValue firstTerm)
        (secondRead : ReadsTerm secondType secondValue secondTerm) :
        ReadsTerm (.sigma domain codomain) pair (.cons firstTerm secondTerm)
    /-- `readTerm_Γ(Absurd, neutral(Absurd, q)) = (readNeutral_Γ(q) : Absurd)`.
        `neutralRead` reconstructs `q`. The conclusion wraps that term with
        `the Absurd` so comparison can identify inhabitants of the empty
        type, including inside larger normal forms. See `eq-read-back`
        and `def-normal-comparison`. -/
    -- ANCHOR: ReadsTerm.absurd
    | absurd (neutralRead : ReadsNeutral computation term) :
        ReadsTerm .absurd (.neutral .absurd computation) (.the .absurd term)
    -- ANCHOR_END: ReadsTerm.absurd
    /-- The fallback is `readTerm_Γ(A, neutral(A, q)) = readNeutral_Γ(q)`.
        The `plain` premise selects the expected type heads for this equation.
        The typing assumptions relate the stored type to the expected type.
        `neutralRead` supplies the syntax of `q`, which is the result of this
        rule. See `eq-read-back`. -/
    -- ANCHOR: ReadsTerm.neutral
    | neutral
        (plain : PlainNeutralType expected)
        (neutralRead : ReadsNeutral computation term) :
        ReadsTerm expected (.neutral stored computation) term
    -- ANCHOR_END: ReadsTerm.neutral

  /-- `ReadsNeutral computation term` reconstructs a blocked computation as
      syntax, including the annotated operands supplied by evaluation. -/
  -- ANCHOR: ReadsNeutral
  inductive ReadsNeutral : {n : Nat} → Neutral n → Term n → Prop where
  -- ANCHOR_END: ReadsNeutral
    /-- `readNeutral_Γ(x) = x`. The neutral variable and its syntax use
        the same index in `Γ`, preserving the variable's binding identity.
        See `def-context` and `eq-neutrals`. -/
    -- ANCHOR: ReadsNeutral.var
    | var (index : Fin n) : ReadsNeutral (.var index) (.var index)
    -- ANCHOR_END: ReadsNeutral.var
    /-- `readNeutral_Γ(app(q, ⟨A, v⟩)) = readNeutral_Γ(q) readTerm_Γ(A, v)`.
        The first premise reconstructs the blocked function. The second
        reads the saved argument at its saved type, so it receives whichever
        η-expansion that type calls for. See `eq-neutrals` and the neutral
        read-back paragraph after `eq-read-back`. -/
    -- ANCHOR: ReadsNeutral.app
    | app
        (functionRead : ReadsNeutral function functionTerm)
        (argumentRead : ReadsTerm argument.type argument.value argumentTerm) :
        ReadsNeutral (.app function argument) (.app functionTerm argumentTerm)
    -- ANCHOR_END: ReadsNeutral.app
    /-- `readNeutral_Γ(car(q)) = car(readNeutral_Γ(q))`. The premise
        reconstructs the blocked pair and the conclusion restores its first
        projection. See `eq-neutrals` and the neutral read-back paragraph
        after `eq-read-back`. -/
    | car (pairRead : ReadsNeutral pair pairTerm) :
        ReadsNeutral (.car pair) (.car pairTerm)
    /-- `readNeutral_Γ(cdr(q)) = cdr(readNeutral_Γ(q))`. The premise
        reconstructs the blocked pair and the conclusion restores its second
        projection. See `eq-neutrals` and the neutral read-back paragraph
        after `eq-read-back`. -/
    | cdr (pairRead : ReadsNeutral pair pairTerm) :
        ReadsNeutral (.cdr pair) (.cdr pairTerm)
    /-- The blocked induction `indNat_i(q, w_M, w_b, w_s)` reads back to
        `ind-Nat(readNeutral_Γ(q), M, b, s)` with its level `i`. Each of `M`,
        `b`, and `s` comes from a `readTerm_Γ` premise at the corresponding
        stored operand type. See `eq-neutrals`, the neutral read-back
        paragraph after `eq-read-back`, and `appendix-elaboration`. -/
    | indNat (level : Nat)
        (targetRead : ReadsNeutral target targetTerm)
        (motiveRead : ReadsTerm motive.type motive.value motiveTerm)
        (baseRead : ReadsTerm base.type base.value baseTerm)
        (stepRead : ReadsTerm step.type step.value stepTerm) :
        ReadsNeutral (.indNat target motive base step level)
          (.indNat targetTerm motiveTerm baseTerm stepTerm level)
    /-- The blocked transport `replace_i(q, w_M, w_b)` reads back to
        `replace(readNeutral_Γ(q), M, b)` with its level `i`. The proof
        stays neutral. The motive and base are read as terms at the saved
        family type and left endpoint fiber, respectively. See `eq-neutrals`,
        the neutral read-back paragraph after `eq-read-back`, and
        `appendix-elaboration`. -/
    | replace (level : Nat)
        (proofRead : ReadsNeutral proof proofTerm)
        (motiveRead : ReadsTerm motive.type motive.value motiveTerm)
        (baseRead : ReadsTerm base.type base.value baseTerm) :
        ReadsNeutral (.replace proof motive base level) (.replace proofTerm motiveTerm baseTerm level)
    /-- For blocked `indAbsurd_i(q, w_A)`, use `(readNeutral_Γ(q) : Absurd)`
        as the scrutinee. The `resultTypeRead` premise reads the requested
        result type from `w_A` at its saved universe, and the conclusion
        keeps `i`. The scrutinee annotation lets the empty-type equality
        rule apply inside the eliminator. See `eq-neutrals`, the neutral
        read-back paragraph after `eq-read-back`, and `def-normal-comparison`. -/
    | indAbsurd (level : Nat)
        (targetRead : ReadsNeutral target targetTerm)
        (resultTypeRead : ReadsTerm resultType.type resultType.value resultTypeTerm) :
        ReadsNeutral (.indAbsurd target resultType level)
          (.indAbsurd (.the .absurd targetTerm) resultTypeTerm level)
end

end Tartlet.Semantics
