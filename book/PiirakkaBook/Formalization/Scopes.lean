import PiirakkaBook.Examples
import Tartlet.Semantics.Weakening
import Tartlet.Semantics.Evaluation
import PiirakkaBook.Diagrams

open Verso.Genre Manual InlineLean
open Verso.Code.External
open PiirakkaBook
open Tartlet.Semantics

set_option verso.exampleProject ".."
set_option verso.exampleModule "Tartlet.Semantics.Weakening"

#doc (Manual) "Scopes and fresh variables" =>
%%%
tag := "scopes"
%%%

The {ref "evaluation"}[previous section] showed that evaluation stops at a
`lambda`. The value of a function is a closure, and the body in it is not
evaluated. The same holds for the codomain of a `Pi`.

Some rules have to look into such a body all the same. The interpreter
prints the normal form of a function, and the body is part of it. The
checker compares two function types, and their codomains are part of them.
There is one way to get at the body of a closure, which is to apply the
closure. When no argument is at hand, the rules apply it to a variable
that stands for an argument that is not known. The first chapter called
this a *fresh variable*.

On paper, a fresh variable is a name that is not in use yet. The
formalization has no names, so it has to say this in another way. A fresh
variable is made by moving to a scope that has one more name in it. This
section defines that move. The rules of the next two sections rely on it
wherever they go under a binder.

# Going under a binder

```tartlet (output := "(the (Pi ((x0 Nat)) (Pi ((x1 Nat)) Nat)) (lambda (x0) (lambda (x1) x0)))")
(the (Pi ((n Nat)) (Pi ((y Nat)) Nat))
  (lambda (n) (lambda (y) n)))
```

The value of this expression is a closure, and a closure cannot be
printed as it is. Its body is syntax that has not been evaluated, and the
variables in that syntax refer to an environment. To print the function,
the interpreter needs the value of the body, and it gets one in three
steps.

* It makes a neutral variable of type `Nat`. This is the fresh variable.
  It stands for an `n` about which nothing is known.
* It applies the closure to that variable, with the relation `Applies` of
  the previous section. The result is the value of the body.
* It prints that value, and writes `(lambda (x0) …)` around it.

The first chapter described this as the line for function types in the
definition of {ref "definitional-equality"}[read-back].

$$`R(\Pi(x:A).\,B,\; f) = \lambda x.\,R(B,\; f\,x)`

The $`f\,x` on the right is the application to the fresh variable. This
section is about that application and about the variable. How the result
is turned into syntax is the subject of the
{ref "read-back"}[next section].

In the example the three steps happen twice. Applied to a fresh `n`, the
closure gives the value of `(lambda (y) n)`, which is a closure again.
That closure is applied to a fresh `y`, and the result is `n`.

So there are two scopes in which values are built, one with `n` alone and
one with `n` and `y`. In Lean these are the types `Value 1` and `Value 2`,
and the two variables look as follows in them.

:::table +header
*
  * In Tartlet
  * As a `Value 1`
  * As a `Value 2`
*
  * `n`
  * `.neutral .nat (.var 0)`
  * `.neutral .nat (.var 1)`
*
  * `y`
  * not in scope
  * `.neutral .nat (.var 0)`
:::

The newest name has index `0`, as it does in the syntax. When `y` comes
into scope, it takes index `0`, and `n` moves from index `0` to index `1`.

This has to happen to every value that mentions `n`, and not to the
variable alone. The value of `(lambda (y) n)` was built in the scope with
one name. It is a closure that has saved the value of `n`, and it must be
brought into the scope with two names before it can be applied to `y`. The
operation that does this is called *weakening*.

# Renaming values

Weakening is a special case of renaming.

```anchor Renaming (module := Tartlet.Semantics.Binding)
abbrev Renaming (n m : Nat) := Fin n → Fin m
```

A renaming from scope `n` to scope `m` is a function on indices. It says
which index each of the `n` names has among the `m` names.
`value.rename ρ` applies the renaming `ρ` to every neutral variable in
`value`, and turns a `Value n` into a `Value m`.

There are five functions with the name `rename`, one for each of the five
types of the {ref "values"}[section on values], and they are defined
together. Most of their cases pass the renaming on to the parts of the
value and change nothing else. The renaming is used in one place, the case
for a neutral variable, which reads `.var index => .var (ρ index)`.

Two of the five are worth quoting.

```anchor Closure.rename
  def Closure.rename (ρ : Renaming n m) (closure : Closure n) : Closure m :=
    match closure with
    | .syntax environment body => .syntax (environment.rename ρ) body
```

```anchor Environment.rename
  def Environment.rename (ρ : Renaming n m)
      (environment : Environment n slots) : Environment m slots :=
    match environment with
    | .empty => .empty
    | .extend prior value => .extend (prior.rename ρ) (value.rename ρ)
```

Renaming a closure renames the values in its environment, one after the
other. The body is returned as it was.

The reason is the difference between the two numbers of an environment.
A variable in the body of a closure is a slot of the environment, and it
does not refer to a name of the scope. Only the values stored in the
environment do that. The type shows it: `rename` turns an
`Environment n slots` into an `Environment m slots`. The scope of the
values changes, and the number of slots stays.

This is simpler than renaming syntax. The function `Syntax.rename` has to
go into the body of every binder and adjust the renaming on the way. For
values no such step is needed, because a closure keeps its body closed.

# Weakening

```anchor Value.weaken
def Value.weaken (value : Value n) : Value (n + 1) := value.rename Fin.succ
```

`Fin.succ` adds one to an index. Weakening therefore moves a value from
scope `n` into scope `n + 1`. Every neutral variable goes up by one, and
index `0` is left free for a new name. `Closure.weaken` and
`Environment.weaken` are defined in the same way. This is the counterpart
for values of the function `Syntax.weaken` from the
{ref "scoped-syntax"}[section on syntax].

A value without neutral variables is not changed. Only its type is.

```lean
example : (Value.zero : Value 1).weaken = .zero := rfl
```

The variable `n` of the example moves from index `0` to index `1`, as in
the table above.

```lean
def unknownN : Value 1 := .neutral .nat (.var 0)

example : unknownN.weaken = .neutral .nat (.var 1) := rfl
```

The value of `(lambda (y) n)` is a closure. Its environment has one value,
the unknown `n`. In its body, `y` is the variable with index `0` and `n`
the variable with index `1`.

```lean
def constantN : Value 1 :=
  .lam (.syntax (.extend .empty unknownN) (.var 1))

example :
    constantN.weaken
      = .lam (.syntax
          (.extend .empty (.neutral .nat (.var 1)))
          (.var 1)) :=
  rfl
```

The result contains `.var 1` twice, and weakening changed only one of
them. The first is the neutral variable in the environment. It was
`.var 0` and has moved up. The second is the body of the closure. It is
syntax and points to a slot of the environment, and it is the same as
before.

The following picture shows `constantN` and `constantN.weaken` side by
side. The second half is drawn from the value that `weaken` returns, with
`y` as the new name.

```diagram
PiirakkaBook.Diagrams.weakenFigure ["n"] "y" constantN
```

The scope has grown by the name `y`, which has taken index `0`. The
orange arrow still ends at `n`, and for that the neutral variable had to
change from `.var 0` to `.var 1`. The blue arrow has not moved, and the
body is the same text.

# The fresh variable

```anchor freshNeutral
def Value.freshNeutral (type : Value n) : Value (n + 1) :=
  .neutral type.weaken (.var 0)
```

`type.freshNeutral` is the fresh variable of the given type. It is a value
in the larger scope, and it is the neutral variable with index `0` there,
the index that weakening leaves free.

```lean
example :
    (Value.nat : Value 1).freshNeutral
      = .neutral .nat (.var 0) :=
  rfl
```

This is `y` from the table: a variable of type `Nat`, made in the scope
with one name, as a value of the scope with two.

The type of the fresh variable is `type.weaken`, because `type` was a
value of the smaller scope. For `Nat` that makes no difference. It does
when the type mentions a variable, as in the following type.

```tartlet (output := "(the U1 (Pi ((x0 U0)) (Pi ((x1 x0)) x0)))")
(Pi ((A U0)) (Pi ((x A)) A))
```

The value of the inner `Pi` keeps its codomain as a closure. To print the
codomain, the interpreter opens that closure with a fresh variable for
`x`, and the type of `x` is `A`. In the
scope with `A` alone, `A` is the variable with index `0`. In the scope
with `A` and `x`, the fresh `x` has index `0` and its type `A` has
index `1`.

```lean
def unknownA : Value 1 := .neutral (.universe 0) (.var 0)

example :
    unknownA.freshNeutral
      = .neutral
          (.neutral (.universe 0) (.var 1))
          (.var 0) :=
  rfl
```

On paper, choosing a fresh name comes with a condition: the name must not
occur in anything that is already there. Here no condition is needed. A
value that was weakened contains no neutral variable with index `0`,
because `Fin.succ` never returns `0`. The new variable is new by
construction.

# Opening a closure

The rules use weakening and the fresh variable together, in a premise of
the following form.

```
AppliesClosure codomain.weaken domain.freshNeutral result
```

`AppliesClosure` is the relation `Applies` of the
{ref "evaluation"}[previous section] for a closure.

```anchor AppliesClosure (module := Tartlet.Semantics.Evaluation)
abbrev AppliesClosure
    (closure : Closure n) (argument result : Value n) : Prop :=
  Applies (.lam closure) argument result
```

The premise is read in three parts. Here `codomain` is a closure in scope
`n`, and `domain` is the type of its parameter.

* `domain.freshNeutral` is a new variable of type `domain`. It is a value
  in scope `n + 1`.
* `codomain.weaken` is the closure, moved into the scope in which that
  variable exists. Lean reads it as `Closure.weaken codomain`.
* `result` is the body of the closure, evaluated with the new variable as
  its argument. It is a value in scope `n + 1`.

On paper this is the codomain $`B` at a fresh variable $`x`. The premises
that follow such a premise in a rule work in scope `n + 1`.

The same form occurs with a function value in the place of the closure.

```
Applies function.weaken domain.freshNeutral result
```

This is the application $`f\,x` from the beginning of this section, and it
finishes the example given there. The value of the whole expression is a
closure in the empty scope.

```lean
def constantFunction : Value 0 :=
  .lam (.syntax .empty (.lam (.var 1)))
```

The first step applies it to a fresh `n`. The result is `constantN`, the
value of `(lambda (y) n)` from above.

```lean
example :
    Applies
      constantFunction.weaken
      (Value.nat : Value 0).freshNeutral
      constantN :=
  Applies.beta (Evaluates.lam _)
```

The second step applies `constantN` to a fresh `y`. The result is `n`,
which has index `1` in the scope with two names.

```lean
example :
    Applies
      constantN.weaken
      (Value.nat : Value 1).freshNeutral
      (.neutral .nat (.var 1)) :=
  Applies.beta (Evaluates.var 1)
```

Each step goes from one scope into the next, from `Value 0` to `Value 1`
and from `Value 1` to `Value 2`. In the last proof, `Evaluates.var 1`
looks up the second slot of the weakened closure, which holds
`.neutral .nat (.var 1)`.

What remains is to turn this value into a term. Read-back writes the
neutral variable with index `1` as the variable `.var 1`, and puts the two
`lambda`s around it that it went under. The result is
`.lam (.lam (.var 1))`, the term that the interpreter printed as
`(lambda (x0) (lambda (x1) x0))`. The rules for this are the subject of
the {ref "read-back"}[next section].
