import Tartlet.Semantics.Value

/-!
# Evaluation rules

The spec writes `t ⇓ v` for evaluation to a semantic value. The comments
write `ρ ⊢ t ⇓ v` to make the lexical environment `ρ` explicit. The spec's
symbol `⟼` describes a computation step. A Lean proposition `Evaluates ρ t v`
describes the entire evaluation, including any work required by that step.

Read a constructor as an inference rule. Each named proof argument is a
premise, and the result type is the conclusion. For example, `Evaluates.var i`
has `i` as data and needs no proof premises. The environment is implicit and
can be inferred from the conclusion. `Evaluates.app` takes three proofs and
combines them into a derivation for the application expression.

An `Environment n m` supplies the `m` slots of a `Term m`. Each slot holds a
`Value n`, which can refer to neutrals in scope `n`. A closure captures the
environment while its body has one more slot. When the argument is supplied,
it occupies slot `0` and the captured slots follow it.

For example, `((λy. y) x)` evaluates to `zero` in a one-slot environment
holding `x`'s value. The two occurrences of `Evaluates.var 0` use different
environments. `argumentEval` looks up `x` in the original environment, and
the premise of `Applies.beta` looks up `y` in the extended environment.

```lean
def exampleEnv : Environment 0 1 := .extend .empty .zero

example : Evaluates exampleEnv (.app (.lam (.var 0)) (.var 0)) .zero :=
  Evaluates.app
    (functionEval := Evaluates.lam (.var 0))
    (argumentEval := Evaluates.var 0)
    (valueApplication := Applies.beta (Evaluates.var 0))
```

Spec references use the labels in `docs/language-spec.tex`,
relative to the project root.
-/

namespace Tartlet.Semantics

/-- `ProjectsFirst pair result` says that taking the first component of the
    pair value yields `result`. -/
inductive ProjectsFirst {n : Nat} : Value n → Value n → Prop where
  /-- The spec gives `car ⟨a, d⟩ ⟼ a`. At the value level, a pair already
      contains both component values, so this rule concludes directly that
      `ProjectsFirst (.pair first second) first` holds. See `eq-computation`. -/
  | pair : ProjectsFirst (.pair first second) first
  /-- If `p` synthesizes `Σ(x : A). B`, then `car p` synthesizes `A`.
      When the value of `p` is neutral with blocked computation `q`, this
      rule produces the neutral computation `car(q)` with semantic type `A`.
      See `rule-car` and `eq-neutrals`. -/
  | neutral :
      ProjectsFirst (.neutral (.sigma domain codomain) pair) (.neutral domain (.car pair))

/-- For a motive `M`, the spec gives `Step(M) = Π(k : Nat). Π(ih : M(k)). M(add1 k)`.
    Capture the value of `M` in a closure for the outer codomain. In the
    domain of the inner `Π`, the slots are `k` and `M`. In its codomain the
    slots are `ih`, `k`, and `M`. See `natural-numbers-and-induction`. -/
def indNatStepType (motive : Value n) : Value n :=
  let hypothesisType : Term 2 := .app (.var 1) (.var 0)
  let successorType : Term 3 := .app (.var 2) (.add1 (.var 1))
  .pi .nat (.syntax (.extend .empty motive) (.pi hypothesisType successorType))

mutual
  /-- `Evaluates env term value` is the proposition that elaborated `term`
      evaluates to `value` in its lexical environment `env`. -/
  -- ANCHOR: Evaluates
  inductive Evaluates {n : Nat} : {m : Nat} →
      Environment n m → Term m → Value n → Prop where
  -- ANCHOR_END: Evaluates
    /-- For a definition `x : A := v`, the spec gives `x ⟼ v`. For an unknown
        local `x : A`, evaluation yields a neutral variable of type `A`.
        Both cases read the value already stored in the variable's lexical
        slot. The conclusion uses `env.lookup index` for that value. See
        `evaluation-and-computation` and `eq-computation`. -/
    -- ANCHOR: Evaluates.var
    | var (index : Fin m) : Evaluates env (.var index) (env.lookup index)
    -- ANCHOR_END: Evaluates.var
    /-- The spec gives `(t : A) ⟼ t`. If `ρ ⊢ t ⇓ v`, then
        `ρ ⊢ (t : A) ⇓ v`. The premise `bodyEval` establishes the evaluation
        of `t`. The checker has already validated the annotation type `A`.
        See `eq-computation` and `evaluation-and-computation`. -/
    | the (type : Term m) (bodyEval : Evaluates env body value) :
        Evaluates env (.the type body) value
    /-- A lambda `λx. t` evaluates to the closure of `t` in the current
        environment `ρ`. The conclusion constructs that closure as
        `.lam (.syntax env body)`. Evaluation of `t` happens when the closure
        receives an argument. See `evaluation-and-computation`. -/
    -- ANCHOR: Evaluates.lam
    | lam (body : Term (m + 1)) :
        Evaluates env (.lam body) (.lam (.syntax env body))
    -- ANCHOR_END: Evaluates.lam
    /-- If `ρ ⊢ A ⇓ a`, then `Π(x : A). B` evaluates to a function type with
        domain value `a` and codomain closure `(ρ, B)`. The premise
        `domainEval` gives `a`. Applying the closure to an argument will
        evaluate `B` with that argument bound to `x`.
        See `evaluation-and-computation`. -/
    | pi (codomain : Term (m + 1)) (domainEval : Evaluates env domain domainValue) :
        Evaluates env (.pi domain codomain) (.pi domainValue (.syntax env codomain))
    /-- If `ρ ⊢ A ⇓ a`, then `Σ(x : A). B` evaluates to a pair type with
        first component type `a` and second component type closure `(ρ, B)`.
        The premise `domainEval` gives `a`. Applying the closure to a first
        component will evaluate `B` with that component bound to `x`.
        See `evaluation-and-computation`. -/
    | sigma (codomain : Term (m + 1)) (domainEval : Evaluates env domain domainValue) :
        Evaluates env (.sigma domain codomain) (.sigma domainValue (.syntax env codomain))
    /-- If `ρ ⊢ f ⇓ F` and `ρ ⊢ a ⇓ u`, and applying the value `F` to `u`
        yields `v`, then `ρ ⊢ f a ⇓ v`. The first two premises supply the
        operand values. `valueApplication` establishes the result using the
        rules for applying a lambda or a neutral function.
        See `evaluation-and-computation`, `eq-computation`, and `eq-neutrals`. -/
    -- ANCHOR: Evaluates.app
    | app
        (functionEval : Evaluates env function functionValue)
        (argumentEval : Evaluates env argument argumentValue)
        (valueApplication : Applies functionValue argumentValue result) :
        Evaluates env (.app function argument) result
    -- ANCHOR_END: Evaluates.app
    /-- If `ρ ⊢ a ⇓ v` and `ρ ⊢ d ⇓ w`, then `ρ ⊢ (cons a d) ⇓ pair(v, w)`.
        Each premise gives one component value, and the conclusion builds the
        pair in the same order. See `eq-syntax` and
        `values-and-neutral-computations`. -/
    | cons
        (firstEval : Evaluates env first firstValue)
        (secondEval : Evaluates env second secondValue) :
        Evaluates env (.cons first second) (.pair firstValue secondValue)
    /-- If `ρ ⊢ p ⇓ P` and the first projection of `P` yields `v`, then
        `ρ ⊢ car p ⇓ v`. The `projection` premise handles both the equation
        `car ⟨a, d⟩ ⟼ a` and a blocked `car(q)` when `P` has neutral
        computation `q`. See `eq-computation` and `eq-neutrals`. -/
    | car
        (pairEval : Evaluates env pair pairValue)
        (projection : ProjectsFirst pairValue result) :
        Evaluates env (.car pair) result
    /-- If `ρ ⊢ p ⇓ P` and the second projection of `P` yields `v`, then
        `ρ ⊢ cdr p ⇓ v`. The `projection` premise handles both the equation
        `cdr ⟨a, d⟩ ⟼ d` and a blocked `cdr(q)` whose type depends on the
        first projection. See `eq-computation` and `eq-neutrals`. -/
    | cdr
        (pairEval : Evaluates env pair pairValue)
        (projection : ProjectsSecond pairValue result) :
        Evaluates env (.cdr pair) result
    /-- `U_i` evaluates to the universe value at level `i`. The Universe
        typing rule assigns `U_i` type `U_(i+1)`. Here evaluation preserves
        `level` in the result. See `rule-universe` and
        `values-and-neutral-computations`. -/
    | universe (level : Nat) : Evaluates env (.universe level) (.universe level)
    /-- `Nat` evaluates directly to the semantic type of natural numbers.
        As a primitive type it synthesizes `U0`. See `rule-primitive` and
        `values-and-neutral-computations`. -/
    | nat : Evaluates env .nat .nat
    /-- `Atom` evaluates directly to the semantic type of quoted symbols.
        As a primitive type it synthesizes `U0`. See `rule-primitive` and
        `values-and-neutral-computations`. -/
    | atom : Evaluates env .atom .atom
    /-- `Trivial` evaluates directly to the semantic unit type. As a
        primitive type it synthesizes `U0`. See `rule-primitive` and
        `values-and-neutral-computations`. -/
    | trivial : Evaluates env .trivial .trivial
    /-- `Absurd` evaluates directly to the semantic empty type. As a
        primitive type it synthesizes `U0`. See `rule-primitive` and
        `values-and-neutral-computations`. -/
    | absurd : Evaluates env .absurd .absurd
    /-- `zero` checks at `Nat` and evaluates directly to the zero value.
        The conclusion holds in any environment. See `rule-zero` and
        `values-and-neutral-computations`. -/
    -- ANCHOR: Evaluates.zero
    | zero : Evaluates env .zero .zero
    -- ANCHOR_END: Evaluates.zero
    /-- `add1 t` checks at `Nat` when `t` checks at `Nat`. If `ρ ⊢ t ⇓ v`,
        then `ρ ⊢ add1 t ⇓ add1(v)`. The premise `predecessorEval` supplies
        `v`, and the conclusion constructs its successor even when `v` is
        neutral. See `rule-add1` and `values-and-neutral-computations`. -/
    -- ANCHOR: Evaluates.add1
    | add1 (predecessorEval : Evaluates env predecessor predecessorValue) :
        Evaluates env (.add1 predecessor) (.add1 predecessorValue)
    -- ANCHOR_END: Evaluates.add1
    /-- `sole` checks at `Trivial` and evaluates directly to the unit value.
        The conclusion holds in any environment. See `rule-sole` and
        `values-and-neutral-computations`. -/
    | sole : Evaluates env .sole .sole
    /-- `quote a` checks at `Atom` and evaluates to the atom with symbol
        `a`. The conclusion keeps the symbol supplied by the expression.
        See `rule-quote` and `values-and-neutral-computations`. -/
    | quote (symbol : String) : Evaluates env (.quote symbol) (.quote symbol)
    /-- If `A` is a type in `U_i` and `a` and `b` check at `A`, then
        `a =_A b` synthesizes `U_i`. For evaluation, if `ρ ⊢ A ⇓ T`,
        `ρ ⊢ a ⇓ u`, and `ρ ⊢ b ⇓ v`, the result is the equality type
        `u =_T v`. Each premise supplies one of those three values. See
        `rule-eq` and `values-and-neutral-computations`. -/
    | eq
        (carrierEval : Evaluates env carrier carrierValue)
        (leftEval : Evaluates env left leftValue)
        (rightEval : Evaluates env right rightValue) :
        Evaluates env (.eq carrier left right) (.eq carrierValue leftValue rightValue)
    /-- `same` checks at `a =_A b` when `a` and `b` are definitionally
        equal at `A`. The expected equality type supplies the endpoints
        during checking. Evaluation produces the reflexivity value `.same`
        directly. See `rule-same` and `values-and-neutral-computations`. -/
    | same : Evaluates env .same .same
    /-- If `p` synthesizes `a =_A b`, `M` is a family over `A` with
        codomain universe `U_i`, and `t` checks at `M(a)`, then
        `replace(p, M, t)` synthesizes `M(b)`. The first three premises
        evaluate `p`, `M`, and `t`. The `transport` premise determines the
        result from those values and the inferred level `i`. See
        `rule-replace`, `eq-computation`, and `eq-neutrals`. -/
    | replace (level : Nat)
        (proofEval : Evaluates env proof proofValue)
        (motiveEval : Evaluates env motive motiveValue)
        (baseEval : Evaluates env base baseValue)
        (transport : Transports proofValue motiveValue baseValue level result) :
        Evaluates env (.replace proof motive base level) result
    /-- If `p` checks at `Absurd` and `A` is a type in `U_i`, then
        `ind-Absurd(p, A)` synthesizes `A`. For evaluation, `targetEval`
        establishes that `p` yields a neutral of type `Absurd` with blocked
        computation `q`, and `resultTypeEval` establishes that `A` yields `T`.
        The conclusion is the blocked `indAbsurd_i(q, ⟨U_i, T⟩)` at type `T`.
        The saved operand pairs the result type value with its own universe
        for read-back. See `rule-ind-absurd`, `eq-neutrals`, and
        `appendix-elaboration`. -/
    | indAbsurd (level : Nat)
        (targetEval : Evaluates env target (.neutral .absurd targetNeutral))
        (resultTypeEval : Evaluates env resultType resultTypeValue) :
        Evaluates env (.indAbsurd target resultType level)
          (.neutral resultTypeValue
            (.indAbsurd targetNeutral ⟨.universe level, resultTypeValue⟩ level))
    /-- If `t` checks at `Nat`, `M` is a family over `Nat` into `U_i`, `b`
        checks at `M(zero)`, and `s` checks at `Step(M)`, then
        `ind-Nat(t, M, b, s)` synthesizes `M(t)`. The first four premises
        evaluate those operands. The `induction` premise applies the
        zero, successor, or neutral rule to their values at the recorded
        level `i`. See `rule-ind-nat`, `eq-computation`, and `eq-neutrals`. -/
    -- ANCHOR: Evaluates.indNat
    | indNat (level : Nat)
        (targetEval : Evaluates env target targetValue)
        (motiveEval : Evaluates env motive motiveValue)
        (baseEval : Evaluates env base baseValue)
        (stepEval : Evaluates env step stepValue)
        (induction :
          Inducts targetValue motiveValue baseValue stepValue level result) :
        Evaluates env (.indNat target motive base step level) result
    -- ANCHOR_END: Evaluates.indNat

  /-- `Applies function argument result` relates three semantic values. The
      `Evaluates.app` rule uses it after establishing the two operand values. -/
  -- ANCHOR: Applies
  inductive Applies {n : Nat} : Value n → Value n → Value n → Prop where
  -- ANCHOR_END: Applies
    /-- The β equation is `(λx. t) u ⟼ t[u/x]`, where `t[u/x]` substitutes `u`
        for `x` without capture. Here `argument` is the value of `u`. The
        `bodyEval` premise evaluates `t` with that value in the argument slot
        of the saved environment. The conclusion gives the closure
        application the same result. See `eq-computation`. -/
    -- ANCHOR: Applies.beta
    | beta (bodyEval : Evaluates (saved.extend argument) body result) :
        Applies (.lam (.syntax saved body)) argument result
    -- ANCHOR_END: Applies.beta
    /-- If `f` has function type `Π(x : A). B` and `u` has type `A`, the
        result type of `f u` is `B(u)`. For a neutral function with blocked
        computation `q`, the spec records `app(q, ⟨A, u⟩)` at that result type.
        `codomainApplication` establishes `B(u)` by applying the codomain
        closure to `u`. The stored pair supplies the type `A` and the value
        `u` for read-back. See `rule-app` and `eq-neutrals`. -/
    -- ANCHOR: Applies.neutral
    | neutral
        (codomainApplication : Applies (.lam codomain) argument resultType) :
        Applies (.neutral (.pi domain codomain) function) argument
          (.neutral resultType (.app function ⟨domain, argument⟩))
    -- ANCHOR_END: Applies.neutral

  /-- `ProjectsSecond pair result` says that taking the second component of
      the pair value yields `result`. -/
  inductive ProjectsSecond {n : Nat} : Value n → Value n → Prop where
    /-- The spec gives `cdr ⟨a, d⟩ ⟼ d`. At the value level, a pair already
        contains both component values, so this rule concludes directly that
        `ProjectsSecond (.pair first second) second` holds. See `eq-computation`. -/
    | pair : ProjectsSecond (.pair first second) second
    /-- If `p` synthesizes `Σ(x : A). B`, then `cdr p` synthesizes `B(car p)`.
        For a neutral pair with blocked computation `q`, its first projection
        is the neutral `car(q)` of type `A`. `codomainApplication` applies
        the codomain closure to that first projection. The conclusion uses
        the resulting type for the blocked `cdr(q)`.
        See `rule-car`, `rule-cdr`, and `eq-neutrals`. -/
    | neutral
        (codomainApplication : Applies (.lam codomain) (.neutral domain (.car pair)) resultType) :
        ProjectsSecond (.neutral (.sigma domain codomain) pair) (.neutral resultType (.cdr pair))

  /-- `Transports proof motive base level result` relates the evaluated
      operands of `replace` to its result. `level` is the universe level
      of the motive's codomain. -/
  inductive Transports {n : Nat} : Value n → Value n → Value n → Nat → Value n → Prop where
    /-- The spec gives `replace((same : a =_A a), M, t) ⟼ t` and applies
        the equation whenever the proof evaluates to `same`. The typing
        rule for `same` ensures that the endpoints agree definitionally.
        With `.same` as the proof value, the conclusion gives the already
        evaluated `base` as the result. See `eq-computation` and `rule-same`. -/
    | same : Transports .same motive base level base
    /-- For a neutral proof `q` at `a =_A b`, the spec gives a blocked
        `replace_i(q, ⟨Π(x : A). U_i, M⟩, ⟨M(a), v⟩)` of type `M(b)`.
        The left premise computes the base type `M(a)`, and the right
        premise computes the result type `M(b)`. The saved motive has a
        constant universe codomain `U_i`, and the blocked computation
        retains `i` for read-back. See `rule-replace` and `eq-neutrals`. -/
    | neutral
        (leftApplication : Applies motive left baseType)
        (rightApplication : Applies motive right resultType) :
        Transports (.neutral (.eq carrier left right) proof) motive base level
          (.neutral resultType
            (.replace proof ⟨.pi carrier (.constant (.universe level)), motive⟩
              ⟨baseType, base⟩ level))

  /-- `Inducts target motive base step level result` relates the evaluated
      operands of natural induction to its result. `level` records the
      universe of the motive's codomain. -/
  -- ANCHOR: Inducts
  inductive Inducts {n : Nat} :
      Value n → Value n → Value n → Value n → Nat → Value n → Prop where
  -- ANCHOR_END: Inducts
    /-- The spec gives `ind-Nat(zero, M, b, s) ⟼ b`. With `.zero` as the
        scrutinee value, the conclusion gives the already evaluated base
        as the result. See `eq-computation`. -/
    -- ANCHOR: Inducts.zero
    | zero : Inducts .zero motive base step level base
    -- ANCHOR_END: Inducts.zero
    /-- The spec gives `ind-Nat(add1 k, M, b, s) ⟼ s k (ind-Nat(k, M, b, s))`.
        The first premise applies `s` to the predecessor `k`. The second
        gives the induction hypothesis from a derivation at `k`. The last
        applies the function returned by the first premise to that hypothesis.
        See `eq-computation`. -/
    -- ANCHOR: Inducts.add1
    | add1
        (stepAtPredecessor : Applies step predecessor stepFunction)
        (hypothesis :
          Inducts predecessor motive base step level hypothesisValue)
        (stepAtHypothesis : Applies stepFunction hypothesisValue result) :
        Inducts (.add1 predecessor) motive base step level result
    -- ANCHOR_END: Inducts.add1
    /-- For a neutral `t` of type `Nat` with blocked computation `q`, the
        result is `indNat_i(q, w_M, w_b, w_s)` of type `M(t)`. The premises
        give the types `M(zero)` for the saved base and `M(t)` for the result.
        The saved motive is paired with `Π(k : Nat). U_i`, and the saved step
        with `Step(M)`. The conclusion retains all three typed operands and
        the exact level `i` for read-back. See `rule-ind-nat` and `eq-neutrals`. -/
    -- ANCHOR: Inducts.neutral
    | neutral
        (motiveAtZero : Applies motive .zero baseType)
        (motiveAtTarget : Applies motive (.neutral .nat target) resultType) :
        Inducts (.neutral .nat target) motive base step level
          (.neutral resultType
            (.indNat target ⟨.pi .nat (.constant (.universe level)), motive⟩
              ⟨baseType, base⟩ ⟨indNatStepType motive, step⟩ level))
    -- ANCHOR_END: Inducts.neutral
end

/-- The spec writes `B(u)` for applying a family to a semantic argument.
    When `B` is a closure, this abbreviation states that application using
    the same β rule as for lambda values. See `contexts-and-judgments` and
    `eq-computation`. -/
-- ANCHOR: AppliesClosure
abbrev AppliesClosure
    (closure : Closure n) (argument result : Value n) : Prop :=
  Applies (.lam closure) argument result
-- ANCHOR_END: AppliesClosure

end Tartlet.Semantics
