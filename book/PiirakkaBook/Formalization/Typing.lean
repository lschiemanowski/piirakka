import PiirakkaBook.Examples
import PiirakkaBook.Formalization.ReadBack
import Tartlet.Semantics.Typing
import Tartlet.Proofs.Conversion
import PiirakkaBook.Diagrams

open Verso.Genre Manual InlineLean
open Verso.Code.External
open PiirakkaBook
open Tartlet.Semantics

set_option verso.exampleProject ".."
set_option verso.exampleModule "Tartlet.Semantics.Typing"

#doc (Manual) "Typing" =>
%%%
tag := "typing"
%%%

The first chapter had four {ref "judgments"}[typing judgments]: synthesis,
checking, the formation of a type, and the formation of a motive. In Lean
they are four relations that are defined together. Everything from the
earlier sections of this chapter comes together in them. Their rules
evaluate terms, apply closures, open closures with fresh variables, and
compare types by read-back.

This section starts with the context and with a guide to the four
relations. It then reads the rules for an annotation, an application, a
`lambda`, and `ind-Nat` against the rules of the first chapter, each with
a derivation for a Tartlet expression.

# The context
%%%
tag := "semantic-context"
%%%

On paper a context $`\Gamma` is a list of entries. An entry is $`x : A`
for a variable, or $`x : A := v` for a definition. In Lean a context is a
pair of environments.

```anchor SemanticContext (module := Tartlet.Semantics.ContextInterpretation)
structure SemanticContext (n : Nat) where
  types : Environment n n
  values : Environment n n
```

A `SemanticContext n` describes `n` names. Its field `types` holds the
type of each name, and its field `values` holds the value of each name.
Both are environments of the {ref "values"}[section on values], so the
types are values that have been evaluated already. They are not syntax.

Both environments have the type `Environment n n`. There are `n` slots,
and the values in them may mention `n` names. Every entry of the context
takes up a name, whether it has a value or not.

A context grows in two ways, one for each kind of entry.

```anchor SemanticContext.bind (module := Tartlet.Semantics.ContextInterpretation)
def SemanticContext.bind (context : SemanticContext n) (type : Value n) :
    SemanticContext (n + 1) where
  types := context.types.weaken.extend type.weaken
  values := context.values.weaken.extend type.freshNeutral
```

```anchor SemanticContext.define (module := Tartlet.Semantics.ContextInterpretation)
def SemanticContext.define
    (context : SemanticContext n) (type value : Value n) :
    SemanticContext (n + 1) where
  types := context.types.weaken.extend type.weaken
  values := context.values.weaken.extend value.weaken
```

Both functions use the operations of the
{ref "scopes"}[section on scopes]. Everything that the context holds is
weakened, because the scope grows by one name. Then one slot is added to
each environment.

* `context.bind type` is $`\Gamma, x : A`. The new slot of `types` holds
  the type. The new slot of `values` holds `type.freshNeutral`, a variable
  that stands for itself.
* `context.define type value` is $`\Gamma, x : A := v`. The new slot of
  `values` holds the value.

Take a session with `(define x 0)`, and in it the body of a `lambda`
whose parameter `y` has the type `Nat`.

:::table +header
*
  * On paper
  * In Lean
  * `types`
  * `values`
*
  * $`\cdot`
  * `SemanticContext.empty`
  * no slot
  * no slot
*
  * $`x : \mathsf{Nat} := \mathsf{zero}`
  * `afterX`
  * `x` is a `Nat`
  * `x` is `zero`
*
  * $`x : \mathsf{Nat} := \mathsf{zero},\; y : \mathsf{Nat}`
  * `underY`
  * `y` is a `Nat`, `x` is a `Nat`
  * `y` is a neutral variable, `x` is `zero`
:::

```lean
def afterX : SemanticContext 1 :=
  SemanticContext.empty.define .nat .zero

def underY : SemanticContext 2 := afterX.bind .nat

example : underY.types.lookup 0 = .nat := rfl

example :
    underY.values.lookup 0 = .neutral .nat (.var 0) :=
  rfl

example : underY.values.lookup 1 = .zero := rfl
```

In `underY` the newest name `y` is slot `0`, and `x` has moved to slot
`1`.

This is where the environments of evaluation come from. The
{ref "evaluation"}[section on evaluation] wrote its environments by hand.
The typing rules evaluate in `context.values`, which holds the value of
each definition and a neutral variable for each name without a value.

# Four relations

```anchor Synthesizes
  inductive Synthesizes : {n : Nat} →
      SemanticContext n → Expr n → Term n → Value n → Prop where
```

```anchor Checks
  inductive Checks : {n : Nat} →
      SemanticContext n → Expr n → Value n → Term n → Prop where
```

```anchor FormsType
  inductive FormsType : {n : Nat} →
      SemanticContext n → Expr n → Term n → Value n → Nat → Prop where
```

```anchor FormsFamily
  inductive FormsFamily : {n : Nat} → SemanticContext n →
      Expr n → Value n → Term n → Value n → Nat → Prop where
```

Each relation has more arguments than its judgment has parts. The
following table sorts them into what is given and what the judgment finds.

:::table +header
*
  * On paper
  * In Lean
  * Given
  * Found
*
  * $`\Gamma \vdash e \Rightarrow A`
  * `Synthesizes context e t A`
  * the expression `e`
  * the term `t` and the type `A`
*
  * $`\Gamma \vdash e \Leftarrow A`
  * `Checks context e A t`
  * the expression `e` and the type `A`
  * the term `t`
*
  * $`\Gamma \vdash e\;\mathsf{type}_i`
  * `FormsType context e t A i`
  * the expression `e`
  * the term `t`, the value `A` of the type, and the level `i`
*
  * $`\Gamma \vdash M\;\mathsf{family}_i(A)`
  * `FormsFamily context M A t F i`
  * the motive `M` and the domain `A`
  * the term `t`, the value `F` of the motive, and the level `i`
:::

The arguments stand in this order in each relation: the context, then
what is given, then what is found. A relation has no direction of its own,
and "given" and "found" are a way of reading it. It is the reading that
the checker of the next chapter follows.

Three things in the table have no counterpart in the rules of the first
chapter.

* Every relation finds a term `t`. It is the
  {ref "scoped-syntax"}[elaborated form] of the expression, with the
  levels filled in. The typing rules need it because evaluation is defined
  on terms. Where a rule has to evaluate something that it has just
  checked, it evaluates the term.
* A type is a `Value n`. The type that synthesis finds and the type that
  checking is given are values, and not expressions.
* `FormsType` and `FormsFamily` also find a value. A rule that has
  established that `e` is a type goes on to use that type, and for this it
  needs the value.

The four relations refer to each other, and they are defined together.
The following picture shows how. An arrow from one relation to another
carries the names of constructors. Each of these constructors belongs to
the first relation and has a premise that is a statement of the second.

```diagram (cssWidth := "41em")
PiirakkaBook.Diagrams.typingModes
```

The arrow from `Checks` to `Synthesizes` has one name, `conv`. It is the
only way from checking to synthesis: an expression without a checking rule
of its own is checked by synthesizing its type and comparing. In the other
direction there are six names. Synthesis turns to checking wherever a rule
knows the type of a part before it looks at the part, as for the body of
an annotation and the argument of an application.

`FormsType` has the single constructor `type`, which goes to synthesis.
Five constructors of `Synthesizes` have a premise that forms a type.
`FormsFamily` is needed by the two eliminators with a motive, `indNat`
and `replace`. Its constructor `lam` forms a type under a binder, and its
constructor `synth` synthesizes the type of a motive that is not a
`lambda`.

The two loops stand for the constructors with a premise of their own
relation. For `Synthesizes` these are the eliminators, which synthesize
the type of their target. For `Checks` they are the constructors of
values that contain values.

The picture is compared with the Lean definitions when the book is built,
and the build fails if a constructor or a premise is missing from it.

# An annotation

Three short rules are enough for a first derivation.

```anchor Synthesizes.var
    | var (index : Fin n) :
        Synthesizes context (.var index) (.var index)
          (context.types.lookup index)
```

This is rule Var. The conclusion has four arguments after `Synthesizes`.
They are the context, the expression `.var index`, the term `.var index`,
and the type, which is looked up in `context.types`. The first chapter
wrote $`\operatorname{lookupType}(\Gamma, x)` for this.

```anchor Synthesizes.ann
    | ann
        (annotationForms :
          FormsType context annotation annotationTerm annotationType level)
        (bodyChecks : Checks context body annotationType bodyTerm) :
        Synthesizes context (.the annotation body)
          (.the annotationTerm bodyTerm) annotationType
```

$$`\frac{\Gamma \vdash A\;\mathsf{type}_i \qquad \Gamma \vdash t \Leftarrow A}{\Gamma \vdash (t:A) \Rightarrow A} \quad (\mathrm{Ann})`

The two premises of the constructor are the two premises of the rule. The
name `annotationType` occurs three times, and that shows how the pieces
are connected. The first premise finds it as the value of the annotation.
The second premise checks the body against it. The conclusion gives it as
the synthesized type.

The term of the conclusion is `.the annotationTerm bodyTerm`. It is built
from the terms that the two premises found. Every rule does this: the
term of the whole is put together from the terms of the parts.

```anchor FormsType.type
    | type
        (synthesis : Synthesizes context expression term (.universe level))
        (typeEval : Evaluates context.values term typeValue) :
        FormsType context expression term typeValue level
```

$$`\frac{\Gamma \vdash A \Rightarrow S \qquad S \Downarrow \mathcal{U}_i}{\Gamma \vdash A\;\mathsf{type}_i} \quad (\mathrm{Type})`

This is the only constructor of `FormsType`. An expression is a type when
it synthesizes a universe. On paper the synthesized type $`S` had to be
evaluated first. Here synthesis finds a value, so the first premise asks
for `.universe level` directly. The second premise evaluates the term of
the type, in the values of the context. Its result `typeValue` is the
value that the relation finds.

With these rules, `(the Nat zero)` synthesizes `Nat` in the empty context.

:::table +header
*
  * In Tartlet
  * In Lean
*
  * the expression `(the Nat zero)`
  * `.the .nat .zero`
*
  * its term
  * `.the .nat .zero`
*
  * its type `Nat`
  * `.nat`
:::

```lean
example :
    Synthesizes .empty
      (.the .nat .zero) (.the .nat .zero) .nat :=
  Synthesizes.ann
    (annotationForms :=
      FormsType.type Synthesizes.nat Evaluates.nat)
    (bodyChecks := Checks.zero)
```

`Synthesizes.nat` says that `Nat` synthesizes `U0`, and `Evaluates.nat`
says that its value is `.nat`. Together they form the type. `Checks.zero`
checks `zero` against it. The expression and the term are written alike,
because this expression has no eliminator that takes a level. They are an
`Expr 0` and a `Term 0`.

# Application

$$`\frac{\Gamma \vdash f \Rightarrow \Pi(x:A).\,B \qquad \Gamma \vdash u \Leftarrow A}{\Gamma \vdash f\,u \Rightarrow B[u/x]} \quad (\mathrm{App})`

```anchor Synthesizes.app
    | app
        (functionSynth :
          Synthesizes context function functionTerm (.pi domain codomain))
        (argumentChecks : Checks context argument domain argumentTerm)
        (argumentEval : Evaluates context.values argumentTerm argumentValue)
        (codomainAtArgument :
          AppliesClosure codomain argumentValue resultType) :
        Synthesizes context (.app function argument)
          (.app functionTerm argumentTerm) resultType
```

The rule on paper has two premises, and the constructor has four.

:::table +header
*
  * Premise
  * On paper
  * What it says
*
  * `functionSynth`
  * $`\Gamma \vdash f \Rightarrow \Pi(x:A).\,B`
  * the function synthesizes a function type, with `domain` and `codomain`
*
  * `argumentChecks`
  * $`\Gamma \vdash u \Leftarrow A`
  * the argument checks against `domain`
*
  * `argumentEval`
  * the $`u` in $`B[u/x]`
  * the argument has the value `argumentValue`
*
  * `codomainAtArgument`
  * $`B[u/x]`
  * the codomain at that value is `resultType`
:::

The last two premises are the substitution $`B[u/x]`, carried out. The
codomain is a closure, and a closure takes a value. So the argument is
evaluated first, and the closure is applied to its value. The premise
`argumentEval` evaluates `argumentTerm`, the term that the premise before
it found. This is the use of the elaborated term that was announced above.

The session of the section on evaluation defined `identity` and applied it
to `zero`. In Lean the context has one definition.

:::table +header
*
  * In Tartlet
  * In Lean
*
  * the type `(Pi ((y Nat)) Nat)`
  * `natFunction`
*
  * the context in which `identity` is defined
  * `identityDefined`
*
  * `(identity zero)`
  * `.app (.var 0) .zero`
*
  * its type `Nat`
  * `.nat`
:::

```lean
def natFunction : Value n := .pi .nat (.syntax .empty .nat)

def identityDefined : SemanticContext 1 :=
  SemanticContext.empty.define natFunction identityValue

example :
    Synthesizes identityDefined
      (.app (.var 0) .zero) (.app (.var 0) .zero) .nat :=
  Synthesizes.app
    (functionSynth := Synthesizes.var 0)
    (argumentChecks := Checks.zero)
    (argumentEval := Evaluates.zero)
    (codomainAtArgument := Applies.beta Evaluates.nat)
```

The function is the name `identity`. Rule Var finds its type in the
context, and that type is a function type. The argument `zero` checks
against the domain `Nat`, and its value is `zero`. The codomain is a
closure whose body is `Nat`, and applied to `zero` it gives `.nat`.

Other rules replace a substitution in the same way.

:::table +header
*
  * Rule
  * On paper
  * In Lean
*
  * App
  * $`B[u/x]`
  * the codomain applied to the value of the argument
*
  * Cons
  * $`B[a/x]`
  * the codomain applied to the value of the first component
*
  * Cdr
  * $`B[\mathsf{car}(p)/x]`
  * the codomain applied to the first projection of the value of the pair
*
  * Ind-Nat
  * $`M(n)`
  * the value of the motive applied to the value of the target
:::

# Functions

$$`\frac{\Gamma, x:A \vdash t \Leftarrow B}{\Gamma \vdash \lambda x.\,t \Leftarrow \Pi(x:A).\,B} \quad (\mathrm{Lam})`

```anchor Checks.lam
    | lam
        (codomainAtFresh :
          AppliesClosure codomain.weaken domain.freshNeutral bodyType)
        (bodyChecks : Checks (context.bind domain) body bodyType bodyTerm) :
        Checks context (.lam body) (.pi domain codomain) (.lam bodyTerm)
```

The conclusion checks a `lambda` against a function type, which is given
as the value `.pi domain codomain`. The premise `bodyChecks` is the
premise of the rule on paper. It checks the body in `context.bind domain`,
which is $`\Gamma, x : A`.

The premise `codomainAtFresh` finds the type of the body. On paper that
type is $`B`, an expression that mentions $`x`. Here the codomain is a
closure, and it has to be opened with a fresh variable to give a type in
the larger scope. The premise has the form that the
{ref "scopes"}[section on scopes] explained.

The two premises use the same fresh variable. The first opens the codomain
with `domain.freshNeutral`. The second checks in `context.bind domain`,
and `bind` puts `domain.freshNeutral` into the values of the context as
the value of the parameter. So the type of the body speaks about the
variable that the body uses.

The body of `(lambda (y) y)` is a variable, and a variable has no checking
rule of its own. It is checked by rule Conv.

$$`\frac{\Gamma \vdash t \Rightarrow A \qquad \Gamma \vdash A \equiv B\;\mathsf{type}}{\Gamma \vdash t \Leftarrow B} \quad (\mathrm{Conv})`

```anchor Checks.conv
    | conv
        (synthesis : Synthesizes context expression term actual)
        (typesAgree : Conversion.TypesAgree actual expected) :
        Checks context expression expected term
```

The expression synthesizes a type `actual`, and that type has to agree
with the type `expected` that checking was given. `TypesAgree` is the
comparison by read-back of the {ref "read-back"}[previous section]. For
the type `Nat` on both sides it holds as follows.

```lean
theorem natAgrees :
    Conversion.TypesAgree (n := n) .nat .nat :=
  ⟨_, _, ReadsType.nat, ReadsType.nat, NormalEq.refl _⟩
```

Now `(lambda (y) y)` can be checked against `(Pi ((y Nat)) Nat)`.

```lean
theorem identityChecks :
    Checks .empty
      (.lam (.var 0)) natFunction (.lam (.var 0)) :=
  Checks.lam
    (codomainAtFresh := Applies.beta Evaluates.nat)
    (bodyChecks :=
      Checks.conv (Synthesizes.var 0) natAgrees)
```

The codomain at the fresh `y` is `Nat`. The body `y` is checked in the
context with one entry, `y : Nat`. Rule Var finds the type `Nat` for it
there, and `Nat` agrees with `Nat`.

The whole expression of the session, with its annotation, has the
following derivation.

```lean
example :
    Synthesizes .empty
      (.the (.pi .nat .nat) (.lam (.var 0)))
      (.the (.pi .nat .nat) (.lam (.var 0)))
      natFunction :=
  Synthesizes.ann
    (annotationForms :=
      FormsType.type
        (Synthesizes.pi
          (FormsType.type Synthesizes.nat Evaluates.nat)
          (FormsType.type Synthesizes.nat Evaluates.nat))
        (Evaluates.pi _ Evaluates.nat))
    (bodyChecks := identityChecks)
```

The annotation `(Pi ((y Nat)) Nat)` is a type by rule Pi, whose two
premises form the domain and the codomain. Its value is `natFunction`.
The body is the `lambda`, and it checks against that value by the theorem
above.

# Induction

$$`\frac{\begin{gathered}\Gamma \vdash n \Leftarrow \mathsf{Nat} \qquad \Gamma \vdash M\;\mathsf{family}_i(\mathsf{Nat}) \\ \Gamma \vdash b \Leftarrow M(\mathsf{zero}) \qquad \Gamma \vdash s \Leftarrow \operatorname{Step}(M)\end{gathered}}{\Gamma \vdash \mathsf{ind\text{-}Nat}(n;M;b;s) \Rightarrow M(n)} \quad (\mathrm{Ind\text{-}Nat})`

```anchor Synthesizes.indNat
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
```

Four of the seven premises are the four premises of the rule. The other
three compute the types $`M(\mathsf{zero})` and $`M(n)` that the rule
mentions. The third column of the table says what each premise is for the
`ind-Nat` in the body of `double`, where the target is the parameter `n`.

:::table +header
*
  * Premise
  * On paper
  * For `double`
*
  * `targetChecks`
  * $`\Gamma \vdash n \Leftarrow \mathsf{Nat}`
  * `n` checks against `Nat`
*
  * `motiveForms`
  * $`\Gamma \vdash M\;\mathsf{family}_i(\mathsf{Nat})`
  * `(lambda (k) Nat)` is a motive over `Nat` at level `0`
*
  * `motiveAtZero`
  * $`M(\mathsf{zero})`
  * the motive at `zero` is `Nat`
*
  * `baseChecks`
  * $`\Gamma \vdash b \Leftarrow M(\mathsf{zero})`
  * `zero` checks against `Nat`
*
  * `stepChecks`
  * $`\Gamma \vdash s \Leftarrow \operatorname{Step}(M)`
  * the step checks against the step type of the motive
*
  * `targetEval`
  * the $`n` in $`M(n)`
  * the value of `n` is a neutral variable
*
  * `motiveAtTarget`
  * $`M(n)`
  * the motive at that variable is `Nat`
:::

The conclusion is the place where a level enters a term. The expression
`.indNat target motive base step` has four operands. The term has a fifth,
`level`. It is the level that the premise `motiveForms` found, and it is
the number that {ref "evaluation"}[evaluation] stores in a blocked
`ind-Nat`.

The motive of `double` is a `lambda`, and the following constructor of
`FormsFamily` is for that case.

$$`\frac{\Gamma, x:A \vdash B\;\mathsf{type}_i}{\Gamma \vdash \lambda x.\,B\;\mathsf{family}_i(A)} \quad (\mathrm{Family\text{-}Lam})`

```anchor FormsFamily.lam
    | lam
        (bodyForms :
          FormsType (context.bind domain) body bodyTerm bodyValue level) :
        FormsFamily context (.lam body) domain (.lam bodyTerm)
          (.lam (.syntax context.values bodyTerm)) level
```

The body of the motive has to be a type in the context with one more
variable, and its level is the level of the motive. The value of the
motive is written out in the conclusion. It is the closure that
evaluation would give for `.lam bodyTerm` in `context.values`.

The derivation for the `ind-Nat` in `double` is the longest of this
chapter. The context has one entry, `n : Nat`.

```lean
def underN : SemanticContext 1 :=
  SemanticContext.empty.bind .nat

example :
    Synthesizes underN
      (.indNat (.var 0) (.lam .nat) .zero
        (.lam (.lam (.add1 (.add1 (.var 0))))))
      (.indNat (.var 0) (.lam .nat) .zero
        (.lam (.lam (.add1 (.add1 (.var 0))))) 0)
      .nat :=
  Synthesizes.indNat
    (targetChecks :=
      Checks.conv (Synthesizes.var 0) natAgrees)
    (motiveForms :=
      FormsFamily.lam
        (FormsType.type Synthesizes.nat Evaluates.nat))
    (motiveAtZero := Applies.beta Evaluates.nat)
    (baseChecks := Checks.zero)
    (stepChecks :=
      Checks.lam
        (codomainAtFresh :=
          Applies.beta
            (Evaluates.pi _
              (Evaluates.app
                (Evaluates.var 1) (Evaluates.var 0)
                (Applies.beta Evaluates.nat))))
        (bodyChecks :=
          Checks.lam
            (codomainAtFresh :=
              Applies.beta
                (Evaluates.app
                  (Evaluates.var 2)
                  (Evaluates.add1 (Evaluates.var 1))
                  (Applies.beta Evaluates.nat)))
            (bodyChecks :=
              Checks.add1
                (Checks.add1
                  (Checks.conv
                    (Synthesizes.var 0) natAgrees)))))
    (targetEval := Evaluates.var 0)
    (motiveAtTarget := Applies.beta Evaluates.nat)
```

The statement shows the expression and the term next to each other. They
differ in the last `0` of the term, which is the level.

The seven premises come in the order of the table. Six of them are one
line each. The premise `stepChecks` is longer, because the step is two
`lambda`s that are checked against the step type
$`\Pi(k:\mathsf{Nat}).\,\Pi(r:M(k)).\,M(\mathsf{add1}(k))`. Each use of
`Checks.lam` opens one of the two function types. Its premise
`codomainAtFresh` has to compute a type that applies the motive, which is
why an `Evaluates.app` occurs there. In both cases the motive returns
`Nat`. The innermost premise checks `(add1 (add1 r))` against `Nat`.

# What a derivation is

A derivation of `Synthesizes` or `Checks` is two things at once. It is the
proof that an expression has a type, and it fixes the term that evaluation
will work on. The rules are the same ones in both readings, which is why
the first chapter could give the typing rules without mentioning terms.

The term adds nothing but levels. In every constructor of the four
relations, the term in the conclusion has the form of the expression, with
the terms of the parts in the place of the parts. The three eliminators
`ind-Nat`, `replace`, and `ind-Absurd` receive a level in addition.

As with the other relations of this chapter, an expression that has no
type has no derivation. The expression `(zero zero)` cannot synthesize.
Only the constructor `app` ends in an application, and it needs a
synthesis for `zero`, which no rule provides.

```lean
example (context : SemanticContext n)
    (term : Term n) (type : Value n) :
    ¬ Synthesizes context (.app .zero .zero) term type := by
  intro derivation
  cases derivation with
  | app functionSynth => cases functionSynth
```
