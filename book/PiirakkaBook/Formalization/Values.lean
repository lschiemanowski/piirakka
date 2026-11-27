import PiirakkaBook.Examples
import Tartlet.Semantics.Value
import PiirakkaBook.Diagrams

open Verso.Genre Manual InlineLean
open Verso.Code.External
open PiirakkaBook
open Tartlet.Semantics

set_option verso.exampleProject ".."
set_option verso.exampleModule "Tartlet.Semantics.Value"

#doc (Manual) "Values" =>
%%%
tag := "values"
%%%

The first chapter described the {ref "definitional-equality"}[values that
evaluation produces] in words. There were four kinds: constructors applied
to values, function values, type values, and neutral values. In Lean they
are five types that are defined together, because each refers to the
others. This section takes them in three groups.

# The type of values

```anchor Value
  inductive Value (n : Nat) where
    | universe (level : Nat)
    | pi (domain : Value n) (codomain : Closure n)
    | lam (body : Closure n)
    | sigma (domain : Value n) (codomain : Closure n)
    | pair (first second : Value n)
    | nat
    | zero
    | add1 (predecessor : Value n)
    | eq (type left right : Value n)
    | same
    | trivial
    | sole
    | absurd
    | atom
    | quote (symbol : String)
    | neutral (type : Value n) (computation : Neutral n)
```

The number `n` plays the same part as in `Syntax Level n`. A value can
contain variables that have no value, such as the parameter of a `lambda`
whose body is being checked. Such a variable is stored as an index into the
names in scope, and `n` is the number of those names. A `Value 0` contains
no such variable, and a `Value 2` may mention two.

The four kinds of the first chapter can be picked out of the list.

* Constructors applied to values: `zero`, `add1`, `pair`, `same`, `sole`,
  and `quote`.
* The function value `lam`. Its body is a `Closure`, which is explained
  below.
* Type values: `universe`, `nat`, `atom`, `trivial`, and `absurd`, then
  `pi` and `sigma` with a value for the domain and a `Closure` for the
  codomain, and `eq` with values for the type and for both sides.
* The neutral value `neutral`, which consists of a type and a blocked
  computation.

Types and their elements are values of the same Lean type, as they were
expressions of the same grammar. This is why the relation `Checks` of the
{ref "relations"}[first section] takes a `Value n` as the type to check
against.

It is as instructive to see what is missing. There is no constructor for an
annotation, because the value of `(the A t)` is the value of `t`. There is
no constructor for an application, a projection, or another eliminator,
because evaluation carries those out. Where it cannot, the result is a
`neutral`. And there is no constructor for a variable. A variable without a
value is a neutral value as well.

# Closures and environments

A function value has to remember two things: the body of the `lambda`, and
what the names in that body stand for.

```anchor Closure
  inductive Closure (n : Nat) where
    | syntax (environment : Environment n m) (body : Term (m + 1))
```

```anchor Environment
  inductive Environment (n : Nat) : Nat → Type where
    | empty : Environment n 0
    | extend (prior : Environment n m) (value : Value n) :
        Environment n (m + 1)
```

An environment is a list of values, built by adding one value at a time
with `extend`. A closure pairs an environment with a body. The body is a
`Term`, a piece of syntax that has not been evaluated.

The type `Environment n m` has two numbers, and they count different
things.

* `m` is the number of values in the environment. It is the size of the
  scope in which the body was written, so the environment has a value for
  every variable that the body can mention.
* `n` is the scope of the values themselves. Each stored value is a
  `Value n`.

The body of a closure has the type `Term (m + 1)`. It has one variable more
than the environment has values. That variable is the parameter, and it
gets its value when the function is applied. The number `m` is not an
argument of `Closure`. It is a variable of the constructor, so every
closure has its own.

This is how the formalization does without substitution. A rule of the
first chapter that substitutes an argument $`u` for $`x` in a body $`t`
would build a new expression $`t[u/x]`. Here the body is left alone, and
the value of $`u` is added to the environment.

Looking up a variable in an environment follows the indices of the
{ref "scoped-syntax"}[previous section]. Index `0` is the value that was
added last.

```anchor lookup
def Environment.lookup (environment : Environment n m) : Fin m → Value n :=
  match environment with
  | .empty => Fin.elim0
  | .extend prior value => Fin.cases value prior.lookup
```

```lean
example :
    (Environment.extend (.extend .empty .zero) (.add1 .zero)
      : Environment 0 2).lookup 0 = .add1 .zero :=
  rfl
```

One closure is defined once and used in several places.

```anchor constant
def Closure.constant (value : Value n) : Closure n :=
  .syntax (.extend .empty value) (.var 1)
```

Its environment holds the single value `value`. Its body is the variable
with index `1`. When the closure is applied, the argument becomes index
`0`, and index `1` is the stored value. So this is the function that
ignores its argument and returns `value`. Evaluation uses it to build the
type of a motive, a function type whose codomain is a fixed universe.

# Neutral values

```anchor Neutral
  inductive Neutral (n : Nat) where
    | var (index : Fin n)
    | app (function : Neutral n) (argument : TypedValue n)
    | car (pair : Neutral n)
    | cdr (pair : Neutral n)
    | indNat (target : Neutral n) (motive base step : TypedValue n)
        (level : Nat)
    | replace (proof : Neutral n) (motive base : TypedValue n) (level : Nat)
    | indAbsurd (target : Neutral n) (resultType : TypedValue n)
        (level : Nat)
```

```anchor TypedValue
  structure TypedValue (n : Nat) where
    type : Value n
    value : Value n
```

A `Neutral n` is a blocked computation, as the first chapter defined it: a
variable, or an eliminator whose target is itself neutral. The variable is
an index into the `n` names of the scope. This is the place where the
number `n` of `Value n` is used.

The first operand of each eliminator is the neutral target. The other
operands have the type `TypedValue`, a structure with two fields. Such an
operand is a value together with its type. The types are stored because
read-back is directed by types. To write the argument of a blocked
application as a normal form, read-back has to know at which type to read
it back, and the stored type says so. For the same reason the constructor
`neutral` of `Value` stores the type of the whole blocked computation.

The three eliminators with a motive or a result type also store a `level`.
It is the number that elaboration put into the term. The next section
shows what evaluation does with it.

A variable of type `Nat`, and a function variable applied to `zero`, look
as follows as values. In the second example the scope has one name, the
function, and the function type is not dependent.

```lean
example : Value 1 := .neutral .nat (.var 0)

example : Value 1 :=
  .neutral .nat
    (.app (.var 0) ⟨.nat, .zero⟩)
```

The angle brackets build a `TypedValue` from its two fields.

# Two kinds of variable

A function value contains variables of two kinds, and they refer to
different things. Take the value of `(lambda (y) (cons y n))` in a scope
in which `n` is a variable of type `Nat` without a value.

```lean
def pairClosure : Value 1 :=
  .lam (.syntax
    (.extend .empty (.neutral .nat (.var 0)))
    (.cons (.var 0) (.var 1)))
```

```diagram (cssWidth := "37em")
PiirakkaBook.Diagrams.closureWithKey ["n"] pairClosure
```

The picture is drawn from the value `pairClosure` itself. The closure is
the shaded box. It consists of an environment with one stored value, and a
body.

The blue arrows start at the variables of the body. A variable of the
body is a slot. Slot `0` is the argument, which is supplied when the
function is applied, and the slots after it are the stored values. The
body has `m + 1` slots to refer to when the environment has `m` values.

The orange arrow starts at a neutral variable inside a stored value. A
neutral variable is a name in scope. It leaves the closure, because the
names in scope are not part of it.

These are the two numbers of `Environment n m`. The number `m` counts the
stored values, and so the targets of the blue arrows. The number `n`
counts the names in scope, the targets of the orange arrows. Both kinds
of variable are written `.var`, and the type says which is meant: `.var`
in a `Term` is a slot, and `.var` in a `Neutral` is a name.

# Values and types

These types describe the shape of values and nothing more. Lean accepts
`Value.add1 .same`, the successor of a proof of an equation, as a
`Value 0`. Nothing in the definition of `Value` says that a value has a
type, or that the type stored in a neutral value is the right one.

That is left to the relations of the following sections. Evaluation is only
ever applied to terms that the checker has accepted, and the theorems of
the later chapters show that the values it then produces are the
meaningful ones.
