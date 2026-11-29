import PiirakkaBook.Examples
import Tartlet.Semantics.Evaluation

open Verso.Genre Manual InlineLean
open Verso.Code.External
open PiirakkaBook
open Tartlet.Semantics

set_option verso.exampleProject ".."
set_option verso.exampleModule "Tartlet.Semantics.Evaluation"

#doc (Manual) "Evaluation" =>
%%%
tag := "evaluation"
%%%

The first chapter gave {ref "definitional-equality"}[evaluation] as a list
of computation rules, each of the form $`t \longmapsto t'`. In Lean,
evaluation is a relation between a term and its value.

This section starts with a guide to reading that relation, on the smallest
example that has all its parts. It then goes through application and
induction. Each rule comes with a Tartlet expression and the Lean terms
and values that stand for it, once where the rule computes and once where
it is blocked.

# Reading the relation

```anchor Evaluates
  inductive Evaluates {n : Nat} : {m : Nat} →
      Environment n m → Term m → Value n → Prop where
```

`Evaluates env term value` is a proposition with three arguments. It says
that `term` evaluates to `value` when the variables of the term have the
values that `env` holds for them. In the notation of the first chapter one
would write $`\rho \vdash t \Downarrow v`.

Take a session in which `x` has been defined as `zero`, and in it the
expression `(add1 x)`. Its value is the number `1`. The three arguments
are the following.

:::table +header
*
  * Argument
  * In Tartlet
  * In Lean
*
  * `env`
  * `x` is `zero`
  * `.extend .empty .zero`
*
  * `term`
  * `(add1 x)`
  * `.add1 (.var 0)`
*
  * `value`
  * `1`
  * `.add1 .zero`
:::

The environment has one slot. It holds the value `zero`, and `x` is the
variable with index `0` that refers to it. Lean accepts the statement with
the following proof, which the next part explains.

```lean
def xIsZero : Environment 0 1 := .extend .empty .zero

example :
    Evaluates xIsZero (.add1 (.var 0)) (.add1 .zero) :=
  Evaluates.add1 (Evaluates.var 0)
```

The types of the three arguments fit together through two numbers. The
term is a `Term m` and has `m` variables. The environment is an
`Environment n m` and has `m` values, one for each variable. The values in
it and the result are of type `Value n`. In the example `m` is `1`, for
`x`, and `n` is `0`, because no value in sight contains a variable without
a value.

The interpreter builds its environment from the definitions of the
session, and the {ref "typing"}[section on typing] shows how. The
environments in this section are written by hand and kept as small as
possible.

Two things differ from the computation rules of the first chapter.

* The relation is between a term and its final value. A computation rule
  describes one step, and many steps may be needed before a value is
  reached. A constructor of `Evaluates` describes the whole evaluation of
  one form. This style is called *big-step*.
* The relation is defined for terms and not for expressions. Evaluation
  comes after checking, and it works on what the checker produced.

# Reading a rule

`Evaluates` has one constructor for each of the 23 forms of term. These
are the two for numbers.

```anchor Evaluates.zero
    | zero : Evaluates env .zero .zero
```

```anchor Evaluates.add1
    | add1 (predecessorEval : Evaluates env predecessor predecessorValue) :
        Evaluates env (.add1 predecessor) (.add1 predecessorValue)
```

As rules on paper they would look like this.

$$`\frac{}{\rho \vdash \mathsf{zero} \Downarrow \mathsf{zero}} \qquad\qquad \frac{\rho \vdash t \Downarrow v}{\rho \vdash \mathsf{add1}(t) \Downarrow \mathsf{add1}(v)}`

A constructor of `Evaluates` is best read from its last line.

* The last line is the conclusion. Its middle argument shows the form of
  term that the rule is for. In `add1` it is `.add1 predecessor`, which
  stands for `(add1 t)` with any term `t`.
* The last argument of the conclusion is the value of that term, here
  `.add1 predecessorValue`.
* The premises say where the parts of that value come from. The premise
  `predecessorEval` says that `predecessorValue` is the value of
  `predecessor` in the same environment.
* The names `env`, `predecessor`, and `predecessorValue` are the variables
  of the rule.

The conclusion of `add1` contains `.add1` twice. The first builds a term
and the second builds a value, as their positions tell. The same holds for
`.zero` in the rule `zero`.

Read in this direction, a rule is an instruction. To evaluate
`(add1 t)`, evaluate `t` and put `add1` around the result. A derivation is
the record of a computation that followed these instructions. In the proof
above, `Evaluates.add1` is the step for `(add1 x)`, and its argument
`Evaluates.var 0` is the step for `x`.

The outermost form of a term decides which constructor comes last in a
derivation, because there is one constructor for each form. The following
table lists a few more forms with their values in an empty environment.

:::table +header
*
  * In Tartlet
  * Term
  * Value
*
  * `Nat`
  * `.nat`
  * `.nat`
*
  * `(the Nat zero)`
  * `.the .nat .zero`
  * `.zero`
*
  * `(cons zero zero)`
  * `.cons .zero .zero`
  * `.pair .zero .zero`
*
  * `(Pi ((y Nat)) Nat)`
  * `.pi .nat .nat`
  * `.pi .nat (.syntax .empty .nat)`
:::

The last row shows that evaluation stops at a binder. The domain of the
`Pi` is evaluated to the value `.nat`. The codomain is in the scope of `y`
and is kept as a closure, the pair of the current environment `.empty` and
the unevaluated body `.nat`.

# Names and functions

A variable evaluates to what the environment holds for it.

```anchor Evaluates.var
    | var (index : Fin m) : Evaluates env (.var index) (env.lookup index)
```

`env.lookup index` is the value in the slot `index`. The argument `index`
is not a premise. It is a piece of data that says which variable is meant,
so the rule has no premise at all. In the example above, `Evaluates.var 0`
proves that `x` evaluates to `zero`.

```lean
example : Evaluates xIsZero (.var 0) .zero :=
  Evaluates.var 0
```

This one constructor covers both kinds of name. For a defined name, the
environment holds the value of the definition. For a name bound by a
`lambda` whose argument is not known, the environment holds a neutral
variable. Both cases come up below.

A `lambda` evaluates to a closure.

```anchor Evaluates.lam
    | lam (body : Term (m + 1)) :
        Evaluates env (.lam body) (.lam (.syntax env body))
```

This constructor has no premise either. Nothing in the body is evaluated.
The value `.lam (.syntax env body)` is a function value that records the
body and the current environment, and that is all. The first chapter said
that evaluation does not enter the body of a `lambda`. Here that is
visible in the missing premise.

For `(lambda (y) y)` in the session with `x`, the pieces are these.

:::table +header
*
  * In Tartlet
  * In Lean
*
  * `(lambda (y) y)`
  * `.lam (.var 0)`
*
  * its value
  * `.lam (.syntax xIsZero (.var 0))`
:::

```lean
example :
    Evaluates xIsZero
      (.lam (.var 0)) (.lam (.syntax xIsZero (.var 0))) :=
  Evaluates.lam (.var 0)
```

Inside the body, `y` is the variable with index `0` and `x` has moved to
index `1`. The closure keeps `xIsZero` so that a later application can
still find `x`.

# Application

The following session defines a function and applies it.

```tartlet (output := "0")
(define identity (the (Pi ((y Nat)) Nat) (lambda (y) y)))
(identity zero)
```

An application evaluates both of its parts and then applies one value to
the other.

```anchor Evaluates.app
    | app
        (functionEval : Evaluates env function functionValue)
        (argumentEval : Evaluates env argument argumentValue)
        (valueApplication : Applies functionValue argumentValue result) :
        Evaluates env (.app function argument) result
```

The third premise uses a relation of its own, `Applies`. Every eliminator
follows this pattern. The constructor of `Evaluates` evaluates the
operands, and a separate relation on values says what the eliminator does
with them.

```anchor Applies
  inductive Applies {n : Nat} : Value n → Value n → Value n → Prop where
```

`Applies function argument result` relates three values. It has two
constructors, for the two things that the value of a function can be. The
first is for a closure.

```anchor Applies.beta
    | beta (bodyEval : Evaluates (saved.extend argument) body result) :
        Applies (.lam (.syntax saved body)) argument result
```

The conclusion takes the closure apart into its saved environment and its
body. The premise evaluates the body in `saved.extend argument`, the saved
environment with the argument added as the value with index `0`. This is
the rule $`(\lambda x.\,t)\,u \longmapsto t[u/x]` without the substitution.
The body is left as it is, and the parameter gets the argument as its
value.

In Lean, the session above consists of these pieces.

:::table +header
*
  * In Tartlet
  * In Lean
*
  * the value of `identity`
  * `.lam (.syntax .empty (.var 0))`
*
  * the session, in which `identity` is defined
  * `.extend .empty identityValue`
*
  * `(identity zero)`
  * `.app (.var 0) .zero`
*
  * its value `0`
  * `.zero`
:::

```lean
def identityValue : Value 0 :=
  .lam (.syntax .empty (.var 0))

def withIdentity : Environment 0 1 :=
  .extend .empty identityValue
```

The rule `app` has three premises, and each is a small statement about
the example. The function is the name `identity`, and its value is in the
environment.

```lean
example : Evaluates withIdentity (.var 0) identityValue :=
  Evaluates.var 0
```

The argument is `zero`.

```lean
example : Evaluates withIdentity .zero .zero :=
  Evaluates.zero
```

The closure applied to `zero` gives `zero`.

```lean
example : Applies identityValue .zero .zero :=
  Applies.beta (Evaluates.var 0)
```

In the last proof, the premise of `beta` asks for the value of the body
`y`, which is the term `.var 0`, in the environment `.extend .empty .zero`.
That is the empty environment of the closure with the argument added. The
environment `withIdentity` of the caller plays no part in it.

The three proofs are the three arguments of `Evaluates.app`.

```lean
example :
    Evaluates withIdentity (.app (.var 0) .zero) .zero :=
  Evaluates.app
    (functionEval := Evaluates.var 0)
    (argumentEval := Evaluates.zero)
    (valueApplication := Applies.beta (Evaluates.var 0))
```

`Evaluates.var 0` occurs twice and means two different things. In
`functionEval` it looks up `identity` in the environment of the session.
Inside `beta` it looks up `y` in the environment of the closure.

`Evaluates` and `Applies` refer to each other: `app` has a premise about
`Applies`, and `beta` has a premise about `Evaluates`. The two relations
are defined together, along with the relations for the other eliminators.

# A blocked application

In the next expression, the function that is applied has no value.

```tartlet (output := "(the (Pi ((x0 (Pi ((x0 Nat)) Nat))) Nat) (lambda (x0) (x0 0)))")
(the (Pi ((f (Pi ((y Nat)) Nat))) Nat)
  (lambda (f) (f zero)))
```

To print the normal form, the interpreter has to evaluate the body
`(f zero)` while `f` stands for an unknown function. The term is the one
from before, `.app (.var 0) .zero`. What has changed is the environment.
Its slot holds a neutral variable now.

:::table +header
*
  * In Tartlet
  * In Lean
*
  * the type `(Pi ((y Nat)) Nat)`
  * `.pi .nat (.syntax .empty .nat)`
*
  * `f`, a variable of that type
  * `.neutral natToNat (.var 0)`
*
  * `(f zero)`
  * `.app (.var 0) .zero`
*
  * its value, a blocked application of type `Nat`
  * `.neutral .nat (.app (.var 0) ⟨.nat, .zero⟩)`
:::

```lean
def natToNat : Value 1 := .pi .nat (.syntax .empty .nat)

def withUnknown : Environment 1 1 :=
  .extend .empty (.neutral natToNat (.var 0))
```

The type is `Environment 1 1`. There is one slot, as before, and the
values may now mention one name, which is `f`.

The table has `.var 0` in two roles. In the term `.app (.var 0) .zero` it
is a variable of the syntax and points to a slot of the environment. In
the two values it is a neutral variable and stands for the name `f`
itself. Evaluation goes from the first to the second by looking up the
slot.

The second constructor of `Applies` is for this case.

```anchor Applies.neutral
    | neutral
        (codomainApplication : Applies (.lam codomain) argument resultType) :
        Applies (.neutral (.pi domain codomain) function) argument
          (.neutral resultType (.app function ⟨domain, argument⟩))
```

The last two lines are the conclusion. They say that a neutral value
whose type is a function type, applied to an argument, is a neutral value
again. In the example the variables of the rule are the following.

:::table +header
*
  * In the rule
  * In the example
  * In Tartlet
*
  * `domain`
  * `.nat`
  * `Nat`, the type of `y`
*
  * `codomain`
  * `.syntax .empty .nat`
  * `Nat`, the result type, as a closure
*
  * `function`
  * `.var 0`
  * `f`
*
  * `argument`
  * `.zero`
  * `zero`
*
  * `resultType`
  * `.nat`
  * `Nat`, the type of `(f zero)`
:::

The result has two parts, as every neutral value does. The blocked
computation is `.app function ⟨domain, argument⟩`, the neutral function
and the argument. The argument is stored together with `domain`, which is
its type. The other part is the type of the whole, `resultType`.

The premise computes that type. The type of an application is the
codomain of the function type at the argument. The codomain is a closure,
and `Applies (.lam codomain) argument resultType` applies it to the
argument like a function. This is rule App of the first chapter at work
inside evaluation. A neutral value carries its type, so evaluation has to
compute the type when it builds the value.

In the example the codomain does not depend on `y`. Applying it is one
`beta` step, in which the body `Nat` evaluates to `.nat`.

```lean
example :
    Applies (.neutral natToNat (.var 0)) .zero
      (.neutral .nat (.app (.var 0) ⟨.nat, .zero⟩)) :=
  Applies.neutral (Applies.beta Evaluates.nat)
```

The evaluation of `(f zero)` is built like the evaluation of
`(identity zero)`.

```lean
example :
    Evaluates withUnknown (.app (.var 0) .zero)
      (.neutral .nat (.app (.var 0) ⟨.nat, .zero⟩)) :=
  Evaluates.app
    (functionEval := Evaluates.var 0)
    (argumentEval := Evaluates.zero)
    (valueApplication :=
      Applies.neutral (Applies.beta Evaluates.nat))
```

The first two premises have the same proofs as before. The third differs,
because the value found in the environment is neutral and not a closure.
The term does not decide which constructor of `Applies` is used. The value
of the function does.

# Induction

The other eliminators follow the same plan. This part uses a function
that doubles a number.

```tartlet (output := "2")
(define double
  (the (Pi ((n Nat)) Nat)
    (lambda (n)
      (ind-Nat n
        (lambda (k) Nat)
        zero
        (lambda (k) (lambda (r) (add1 (add1 r))))))))
(double 1)
```

The constructor for `ind-Nat` evaluates the four operands and hands the
values to the relation `Inducts`.

```anchor Evaluates.indNat
    | indNat (level : Nat)
        (targetEval : Evaluates env target targetValue)
        (motiveEval : Evaluates env motive motiveValue)
        (baseEval : Evaluates env base baseValue)
        (stepEval : Evaluates env step stepValue)
        (induction :
          Inducts targetValue motiveValue baseValue stepValue level result) :
        Evaluates env (.indNat target motive base step level) result
```

```anchor Inducts
  inductive Inducts {n : Nat} :
      Value n → Value n → Value n → Value n → Nat → Value n → Prop where
```

`Inducts target motive base step level result` takes the values of the
four operands and the level that the checker stored in the term, and
relates them to the result. For `double`, three of the operands do not
depend on `n`, and their values are these.

:::table +header
*
  * Operand
  * In Tartlet
  * In Lean
*
  * motive
  * `(lambda (k) Nat)`
  * `.lam (.syntax .empty .nat)`
*
  * base
  * `zero`
  * `.zero`
*
  * step
  * `(lambda (k) (lambda (r) (add1 (add1 r))))`
  * `.lam (.syntax .empty (.lam (.add1 (.add1 (.var 0)))))`
:::

```lean
def doubleMotive : Value n := .lam (.syntax .empty .nat)

def doubleStep : Value n :=
  .lam (.syntax .empty (.lam (.add1 (.add1 (.var 0)))))
```

The level is `0`, because the motive returns `Nat`, a type in `U0`. The
definitions are closures with an empty environment, which is enough
because their bodies mention no name from outside.

`Inducts` has one constructor for each computation rule of `ind-Nat` and
one for a neutral target.

```anchor Inducts.zero
    | zero : Inducts .zero motive base step level base
```

This is $`\mathsf{ind\text{-}Nat}(\mathsf{zero};M;b;s) \longmapsto b`.
When the target is `.zero`, the result is the base. For `(double 0)`:

```lean
example :
    Inducts (n := 0)
      .zero doubleMotive .zero doubleStep 0
      .zero :=
  Inducts.zero
```

```anchor Inducts.add1
    | add1
        (stepAtPredecessor : Applies step predecessor stepFunction)
        (hypothesis :
          Inducts predecessor motive base step level hypothesisValue)
        (stepAtHypothesis : Applies stepFunction hypothesisValue result) :
        Inducts (.add1 predecessor) motive base step level result
```

This is the rule for a successor,
$`\mathsf{ind\text{-}Nat}(\mathsf{add1}(n);M;b;s) \longmapsto s\;n\;(\mathsf{ind\text{-}Nat}(n;M;b;s))`.
The right-hand side contains three pieces of work, and each is a premise.
For `(double 1)` the target is `.add1 .zero`, the predecessor is `zero`,
and the premises say the following.

:::table +header
*
  * Premise
  * In the rule on paper
  * For `(double 1)`
*
  * `stepAtPredecessor`
  * $`s\;n`
  * the step applied to `0` is the function `(lambda (r) (add1 (add1 r)))`
*
  * `hypothesis`
  * $`\mathsf{ind\text{-}Nat}(n;M;b;s)`
  * the induction for `0` gives `0`
*
  * `stepAtHypothesis`
  * $`s\;n` applied to the hypothesis
  * that function applied to `0` gives `2`
:::

```lean
example :
    Inducts (n := 0)
      (.add1 .zero) doubleMotive .zero doubleStep 0
      (.add1 (.add1 .zero)) :=
  Inducts.add1
    (stepAtPredecessor := Applies.beta (Evaluates.lam _))
    (hypothesis := Inducts.zero)
    (stepAtHypothesis :=
      Applies.beta
        (Evaluates.add1 (Evaluates.add1 (Evaluates.var 0))))
```

The proofs follow the table. The step is a closure whose body is a
`lambda`, so applying it is a `beta` step that ends in `Evaluates.lam`.
The hypothesis is the rule `zero`. The last premise is a `beta` step that
evaluates `(add1 (add1 r))` with `r` as `zero`.

The premise `hypothesis` is a statement of `Inducts` itself. A derivation
for the number three therefore contains one for two, one for one, and one
for zero.

# A blocked induction

The normal form of `double` is a `lambda` whose body is still an
`ind-Nat`. Inside the body the target `n` is a variable without a value,
and neither computation rule applies.

```anchor Inducts.neutral
    | neutral
        (motiveAtZero : Applies motive .zero baseType)
        (motiveAtTarget : Applies motive (.neutral .nat target) resultType) :
        Inducts (.neutral .nat target) motive base step level
          (.neutral resultType
            (.indNat target ⟨.pi .nat (.constant (.universe level)), motive⟩
              ⟨baseType, base⟩ ⟨indNatStepType motive, step⟩ level))
```

The conclusion begins at `Inducts (.neutral .nat target)`. The target is a
neutral value of type `Nat`, and the result is the neutral value in the
last three lines. It consists of a type, `resultType`, and a blocked
`.indNat`. The blocked computation stores the neutral target and the
three other operands, each together with its type. For the body of
`double` the parts are these.

:::table +header
*
  * Part
  * In Lean
  * In Tartlet
*
  * target
  * `.var 0`
  * `n`
*
  * motive and its type
  * `⟨.pi .nat (.constant (.universe 0)), doubleMotive⟩`
  * `(lambda (k) Nat)` of type `(Pi ((k Nat)) U0)`
*
  * base and its type
  * `⟨.nat, .zero⟩`
  * `zero` of type `Nat`
*
  * step and its type
  * `⟨indNatStepType doubleMotive, doubleStep⟩`
  * the step, of the step type for this motive
*
  * type of the whole
  * `.nat`
  * `Nat`
:::

The type of the motive is where the level is used. A motive for `ind-Nat`
is a function from `Nat` to a universe, and the level says which one. The
closure `.constant (.universe level)` of the
{ref "values"}[previous section] is the codomain that returns this
universe for every argument.

The two premises compute the two types that depend on the motive.
`motiveAtZero` applies the motive to `zero` and gives the type of the
base. `motiveAtTarget` applies it to the target and gives the type of the
whole. For `double` the motive is constant, and both are `Nat`. The
function `indNatStepType` builds the
{ref "naturals"}[type of the step] from the motive.

```lean
example :
    Inducts (n := 1)
      (.neutral .nat (.var 0))
      doubleMotive .zero doubleStep 0
      (.neutral .nat
        (.indNat (.var 0)
          ⟨.pi .nat (.constant (.universe 0)), doubleMotive⟩
          ⟨.nat, .zero⟩
          ⟨indNatStepType doubleMotive, doubleStep⟩
          0)) :=
  Inducts.neutral
    (motiveAtZero := Applies.beta Evaluates.nat)
    (motiveAtTarget := Applies.beta Evaluates.nat)
```

The relations for `car`, `cdr`, and `replace` are built in the same way,
with one constructor for a constructor value and one for a neutral target.

The rules leave some terms without a value. `Applies` has no constructor for a function value that is a number.
Applying `zero` to an argument therefore has no result. No rule says that
it fails. There is simply no derivation, as there was none for `IsEven 1`.

```lean
example (argument result : Value n) :
    ¬ Applies .zero argument result := by
  intro derivation
  cases derivation
```

The same holds for an evaluation that would not end. A derivation is a
finite tree, so a term whose evaluation runs forever has no value in this
relation. Whether the terms that the checker accepts always have a value
is a real question, and the theorems of the later chapters answer it.
