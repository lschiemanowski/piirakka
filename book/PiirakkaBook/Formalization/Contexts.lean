import PiirakkaBook.Examples
import PiirakkaBook.Formalization.Typing
import Tartlet.Semantics.ContextWellFormed

open Verso.Genre Manual InlineLean
open Verso.Code.External
open PiirakkaBook
open Tartlet.Semantics

set_option verso.exampleProject ".."
set_option verso.exampleModule "Tartlet.Semantics.ContextWellFormed"

#doc (Manual) "Well-formed contexts" =>
%%%
tag := "well-formed-contexts"
%%%

The typing relations of the {ref "typing"}[previous section] take a
context as an argument, and they take any context. This section says
which contexts make sense. It is short, because the definition is short.
The questions that it raises are answered by the proofs, in the last
chapter.

# A context that makes no sense

The previous section introduced the type
{ref "semantic-context"}[`SemanticContext`] for the context of the typing
rules. A `SemanticContext n` describes `n` names and has two fields. The
field `types` is an environment that holds the type of each name, and the
field `values` is an environment that holds the value of each name. The
previous section built such contexts with the functions `bind` and
`define`, starting from the empty one.

A context can also be written down directly, by giving the two
environments. Nothing in the definition of `SemanticContext` connects
them, and Lean accepts the following one.

```lean
def nonsense : SemanticContext 1 where
  types := .extend .empty .zero
  values := .extend .empty .same
```

This context has one name. Its type is `zero`, which is not a type, and
its value is `same`. On paper it would be the entry
$`x : \mathsf{zero} := \mathsf{same}`.

The typing rules do not object.

```lean
example : Synthesizes nonsense (.var 0) (.var 0) .zero :=
  Synthesizes.var 0
```

Rule Var looks up the type of a variable in the context and asks nothing
about it. So in this context `x` synthesizes the type `zero`. The
derivation is correct, and the statement that it proves is worthless.

This is the situation of the {ref "values"}[section on values] again. The
types of Lean describe the shape of a context, and a separate definition
has to say which contexts are meaningful.

# Building a context

A context makes sense when it was built one entry at a time, and each
entry was justified by a typing derivation in the entries before it.

```anchor SemanticContext.WellFormed
inductive SemanticContext.WellFormed : {n : Nat} →
    SemanticContext n → Prop where
```

`context.WellFormed` is a proposition about one context. Its constructors
follow the ways in which a context grows.

```anchor SemanticContext.WellFormed.empty
  | empty : WellFormed .empty
```

```anchor SemanticContext.WellFormed.define
  | define
      (priorWellFormed : WellFormed context)
      (synthesis : Synthesizes context bodyExpr bodyTerm type)
      (bodyEval : Evaluates context.values bodyTerm value) :
      WellFormed (context.define type value)
```

```anchor SemanticContext.WellFormed.bind
  | bind
      (priorWellFormed : WellFormed context)
      (typeValid : ValidType context type) :
      WellFormed (context.bind type)
```

:::table +header
*
  * Constructor
  * Entry on paper
  * When it is added
*
  * `empty`
  * none
  * at the start of a session
*
  * `define`
  * $`x : A := v`
  * for a form `(define x t)`
*
  * `bind`
  * $`x : A`
  * when a rule goes under a binder
:::

The constructor `define` is the description that the first chapter gave
of a {ref "judgments"}[definition]. The interpreter determines the type
of the expression `t`, which is the premise `synthesis`. It evaluates the
term, which is the premise `bodyEval`. The context then gets an entry
with that type and that value. The premise `priorWellFormed` says that
the context before the entry was well formed already.

The constructor `bind` adds a variable of the type `type`, and its second
premise asks that `type` is a valid type in the context. The next part
says what that means.

A fourth constructor, `defineChecked`, is for a definition whose type is
given and whose body is checked against it. No form of a program adds
such an entry. It is used in the proofs.

Take the following session.

```tartlet (output := "(the (Pi ((x_1 Nat)) Nat) (lambda (x_1) 0))")
(define x 0)
(the (Pi ((y Nat)) Nat) (lambda (y) x))
```

The reader expands the numeral `0` to `(the Nat zero)`. After the first
form the context is `afterX` from the previous section. While the body
of the `lambda` is checked, it is `underY`.

:::table +header
*
  * In Tartlet
  * On paper
  * In Lean
*
  * after `(define x 0)`
  * $`x : \mathsf{Nat} := \mathsf{zero}`
  * `afterX`, which is `SemanticContext.empty.define .nat .zero`
*
  * inside `(lambda (y) …)`
  * $`x : \mathsf{Nat} := \mathsf{zero},\; y : \mathsf{Nat}`
  * `underY`, which is `afterX.bind .nat`
:::

Both are well formed.

```lean
theorem afterX_wellFormed : afterX.WellFormed :=
  SemanticContext.WellFormed.define
    (priorWellFormed := SemanticContext.WellFormed.empty)
    (synthesis :=
      Synthesizes.ann
        (FormsType.type Synthesizes.nat Evaluates.nat)
        Checks.zero)
    (bodyEval := Evaluates.the .nat Evaluates.zero)
```

The premise `synthesis` is the derivation for `(the Nat zero)` from the
previous section. The premise `bodyEval` evaluates that term. An
annotation evaluates to the value of its body, which is `zero`.

```lean
example : underY.WellFormed :=
  SemanticContext.WellFormed.bind
    (priorWellFormed := afterX_wellFormed)
    (typeValid :=
      ValidType.formed
        (FormsType.type Synthesizes.nat Evaluates.nat))
```

The type of `y` is `Nat`, and `Nat` is a valid type because it is the
value of a type expression.

The context `nonsense` was not built in this way, and it was given no
such proof.

# Valid types

```anchor ValidType
  inductive ValidType : {n : Nat} → SemanticContext n → Value n → Prop where
```

`ValidType context type` says that the value `type` is a type in the
context. The plainest reason is the following constructor.

```anchor ValidType.formed
    | formed (formation : FormsType context expression term type level) :
        ValidType context type
```

A value is a valid type when it is the value of some expression that
forms a type in this context. The relation `FormsType` of the previous
section finds such a value, and `formed` forgets the expression, the
term, and the level.

This constructor alone is not enough. Consider how rule Lam uses a
context. It checks the body of a `lambda` in `context.bind domain`, and
`domain` is taken out of the function type that the `lambda` is checked
against. That function type is a value. It may have been computed, for
example by applying the codomain of another function type to an argument.
Then `domain` is the value of a type expression, but of one that was
written in the scope of some closure, and not in the current context.

`ValidType` has three more constructors for such values. One covers a
type that comes out of a closure, and two say that a valid type stays
valid when the context grows. They are defined together with two further
relations, `Denotes` and `Instantiates`, which describe the values that
an environment of a closure may hold. The statements of the theorems
mention `ValidType` only as an assumption, that a given value is a type.
How its other constructors work is the machinery of the proofs, and the
last chapter comes back to it.

# Contexts of terms

There is a second kind of context in the development. It is the context
$`\Gamma` as a piece of syntax.

```anchor Context (module := Tartlet.Semantics.Context)
inductive Context : Nat → Type where
  | empty : Context 0
  | bind (prior : Context n) (type : Term n) : Context (n + 1)
  | define (prior : Context n) (type body : Term n) : Context (n + 1)
```

A `Context n` is a list of `n` entries, built from the left. An entry is
a variable with its type, or a definition with its type and its body.
The types and bodies are terms, and each is in the scope of the entries
before it.

```anchor Context.WellFormed
inductive Context.WellFormed : {n : Nat} →
    Context n → SemanticContext n → Prop where
```

`Context.WellFormed context interpreted` relates a context of terms to a
context of values. It holds when every entry is well typed in the entries
before it, and `interpreted` holds the values of the types and the bodies.
Its constructors are `empty`, `bind`, and `define`, like those of
`Context` itself.

For the entry $`x : \mathsf{Nat} := \mathsf{zero}` the three forms are
these.

:::table +header
*
  * On paper
  * As a context of terms
  * As a context of values
*
  * $`x : \mathsf{Nat} := \mathsf{zero}`
  * `.define .empty .nat .zero`
  * `afterX`
:::

```lean
example :
    Context.WellFormed (.define .empty .nat .zero) afterX :=
  Context.WellFormed.define
    (priorWellFormed := Context.WellFormed.empty)
    (typeForms :=
      FormsType.type Synthesizes.nat Evaluates.nat)
    (bodyChecks := Checks.zero)
    (bodyEval := Evaluates.zero)
```

The type `Nat` forms a type, the body `zero` checks against it, and the
body evaluates to `zero`.

The typing rules and the interpreter work with contexts of values only.
A `SemanticContext` does not record the terms that its values came from.
The contexts of terms are used in the proofs, where a closure has to be
related to the context in which its body was written.

# What the theorems assume

Well-formedness is the hypothesis under which the typing relations mean
something. The theorems of the next chapter about the typing of an
expression begin with the assumption `context.WellFormed`.

The assumption holds for the contexts that the interpreter works with. A
session starts with the empty context and adds an entry for each
definition. The {ref "programs"}[next section] gives the rule for that,
and its premises are the premises of the constructor `define` above.
