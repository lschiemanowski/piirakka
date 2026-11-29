import PiirakkaBook.Examples
import Tartlet.Semantics.Term
import Tartlet.Semantics.Binding
import PiirakkaBook.Diagrams

open Verso.Genre Manual InlineLean
open Verso.Code.External
open PiirakkaBook
open Tartlet.Semantics

set_option verso.exampleProject ".."
set_option verso.exampleModule "Tartlet.Semantics.Syntax"

#doc (Manual) "Scoped syntax" =>
%%%
tag := "scoped-syntax"
%%%

The {ref "syntax"}[grammar of the first chapter] becomes a single data
type. This section goes through it and through the two things that the
grammar did not have: indices in the place of names, and a parameter that
separates what the user writes from what the checker produces.

# The type of syntax

```anchor Syntax
inductive Syntax (Level : Type) : Nat → Type where
  | var (index : Fin n) : Syntax Level n
  | universe (level : Nat) : Syntax Level n
  | the (type body : Syntax Level n) : Syntax Level n
  | pi (domain : Syntax Level n) (codomain : Syntax Level (n + 1)) :
      Syntax Level n
  | lam (body : Syntax Level (n + 1)) : Syntax Level n
  | app (function argument : Syntax Level n) : Syntax Level n
  | sigma (domain : Syntax Level n) (codomain : Syntax Level (n + 1)) :
      Syntax Level n
  | cons (first second : Syntax Level n) : Syntax Level n
  | car (pair : Syntax Level n) : Syntax Level n
  | cdr (pair : Syntax Level n) : Syntax Level n
  | nat : Syntax Level n
  | zero : Syntax Level n
  | add1 (predecessor : Syntax Level n) : Syntax Level n
  | indNat (target motive base step : Syntax Level n)
      (level : Level := by exact ()) : Syntax Level n
  | eq (type left right : Syntax Level n) : Syntax Level n
  | same : Syntax Level n
  | replace (proof motive base : Syntax Level n)
      (level : Level := by exact ()) : Syntax Level n
  | trivial : Syntax Level n
  | sole : Syntax Level n
  | absurd : Syntax Level n
  | indAbsurd (target resultType : Syntax Level n)
      (level : Level := by exact ()) : Syntax Level n
  | atom : Syntax Level n
  | quote (symbol : String) : Syntax Level n
  deriving Repr, DecidableEq
```

There is one constructor for each form of the grammar. `the` has the type
first and the body second, as in `(the A t)`. `universe` takes the level as
a number, so `U1` is `.universe 1`. `quote` takes the symbol as a string.

The last line asks Lean to generate two things for the type: a way to print
its values, and a test that decides whether two of them are equal.

The type has two parameters that the grammar knows nothing about, `Level`
and a number. `Syntax Level n` is the type of expressions with `n` names in
scope. The next two parts take the parameters in turn, the number first.

# Variables are indices

A variable carries no name. The constructor `var` takes an `index` of type
`Fin n`, the type of the numbers below `n`. The index says which of the `n`
names in scope is meant, counting from the most recently bound one. Index
`0` is the nearest enclosing binder, index `1` the one outside it, and so
on.

A binder makes the scope larger by one. The body of `lam` has the type
`Syntax Level (n + 1)`. For `pi` and `sigma` the domain stays in scope `n`
and the codomain is in scope `n + 1`. The first chapter had to say in words
that the name of a `Pi` is in scope in the codomain and not in the domain.
Here the types of the constructor say it.

The frontend of the interpreter replaces names by indices. The following
blocks show its result for a closed expression, which has the type
`Expr 0`.

```resolved (expr := ".lam (.lam (.var 1))")
(lambda (x) (lambda (y) x))
```

```resolved (expr := ".lam (.lam (.var 0))")
(lambda (x) (lambda (y) y))
```

Inside the two binders, `y` is the nearer one and has index `0`, and `x`
has index `1`. Shadowing needs no rule. A name refers to the nearest binder
of that name, and the index records which binder that was.

```resolved (expr := ".lam (.lam (.var 0))")
(lambda (x) (lambda (x) x))
```

The index of a variable depends on where it occurs. Below, `A` is at
index `0` in the domain of the inner `Pi` and at index `1` in its codomain,
where `x` has come in between.

```resolved (expr := ".pi (.universe 0) (.pi (.var 0) (.var 1))")
(Pi ((A U0)) (Pi ((x A)) A))
```

The following picture draws an arc from each variable to the binder that
it refers to. It is drawn from the result of the frontend for three of
the expressions above.

```diagram (cssWidth := "23em")
PiirakkaBook.Diagrams.bindingFigure [
  "(lambda (x) (lambda (y) x))",
  "(lambda (x) (lambda (x) x))",
  "(Pi ((A U0)) (Pi ((x A)) A))"]
```

The index of a variable is the number of binders that its arc passes
over. In the first expression the arc from `.var 1` passes over the inner
`.lam` and ends at the outer one. In the second it ends at the inner
`.lam` at once. In the third, both arcs end at the outer `.pi`, which
binds `A`. The arc from the domain of the inner `.pi` passes over no
binder, because the inner `.pi` does not bind in its own domain. The arc
from its codomain passes over the inner `.pi`.

Three things follow from this representation.

* Expressions that differ only in the names of bound variables are the same
  value. The second and third example above are equal as Lean terms. Where
  the first chapter compared expressions up to the names of bound
  variables, Lean compares them with the generated equality test.
* An expression cannot mention a name that is not in scope. `Fin 0` has no
  elements, so a closed expression has no `var` outside a binder, and Lean
  rejects one that does when it checks the type.
* The names are gone after this step. The names of bound variables are not
  kept anywhere, which is why the printer of the first chapter had to
  invent `x0`, `x1`, and so on. A top-level definition takes up a slot in
  the scope like a binder does, and the session keeps its name in a
  separate table.

# Expressions and terms

Besides the size of the scope, `Syntax` has the parameter `Level`, which
comes first in `Syntax Level n`. `Level` is a type, and three constructors
use it: `indNat`, `replace`, and `indAbsurd` each take an argument `level`
of type `Level`. The development uses `Syntax` with two choices of `Level`,
and these are its two kinds of syntax.

```anchor Expr
abbrev Expr := Syntax Unit
```

```anchor Term
abbrev Term := Syntax Nat
```

An `Expr` is what the user writes. Its levels have the type `Unit`, which
has one value and carries no information. The declaration
`(level : Level := by exact ())` supplies that value by default, so the
frontend builds an `indNat` from its four operands and never mentions a
level.

A `Term` is what the checker produces. Its levels are numbers. The
{ref "motive-universe"}[family judgment] of the first chapter finds the
universe level of a motive, and the checker stores that level in the
eliminator. For `indAbsurd`, which has a type and not a motive, it stores
the level of that type. Turning an `Expr` into a `Term` is called
*elaboration*. In Tartlet it does nothing else: the two have the same
shape, and they differ in these numbers only.

The level is kept because evaluation needs it. When an eliminator is
blocked on a variable, the value that results stores the type of the
motive, and that type mentions the universe of the motive. The section on
values comes back to this.

The function `eraseLevels` goes the other way and forgets the numbers.

```lean
example :
    (Syntax.indAbsurd (.var 0) .nat 0 : Term 1).eraseLevels
      = (.indAbsurd (.var 0) .nat : Expr 1) :=
  rfl
```

The proof `rfl` is accepted when both sides compute to the same value.

One more operation on syntax is needed later. An expression in scope `n`
is not an expression in scope `n + 1`, because the types differ. It can
be moved there.

```anchor weaken (module := Tartlet.Semantics.Binding)
def Syntax.weaken (expression : Syntax Level n) : Syntax Level (n + 1) :=
  expression.rename Fin.succ
```

`weaken` renames every variable by `Fin.succ`, which adds one to an index.
The new slot is index `0`, and every existing reference moves up to make
room for it.

```lean
example : (Syntax.var 0 : Expr 1).weaken = .var 1 := rfl
```

The same file defines substitution of expressions for variables. No
definition in this chapter uses it. Where a rule of the first chapter
substitutes, the Lean rules work with values, which are the subject of the
next section. Substitution appears again in the proofs only.
