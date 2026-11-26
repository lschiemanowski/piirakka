import PiirakkaBook.Examples

open Verso.Genre Manual
open PiirakkaBook

#doc (Manual) "Universes" =>
%%%
tag := "universes"
%%%

In Tartlet a type is an ordinary expression. It can be given a name, passed
to a function, and returned from one. Like every expression it then needs a
type of its own. The types of types are the *universes*.

# The hierarchy

There is a universe for every natural number: `U0`, `U1`, `U2`, and so on.
The rules write $`\mathcal{U}_i` for the universe of *level* $`i`. The four
primitive types are elements of the first universe.

$$`\frac{K \in \{\mathsf{Nat},\mathsf{Atom},\mathsf{Trivial},\mathsf{Absurd}\}}{\Gamma \vdash K \Rightarrow \mathcal{U}_0} \quad (\mathrm{Primitive})`

A universe is a type as well, and it is an element of the next universe.

$$`\frac{}{\Gamma \vdash \mathcal{U}_i \Rightarrow \mathcal{U}_{i+1}} \quad (\mathrm{Universe})`

Both rules are synthesis rules, so these expressions can be submitted as
they are.

```tartlet (output := "(the U0 Nat)\n(the U0 Absurd)\n(the U1 U0)\n(the U2 U1)")
Nat
Absurd
U0
U1
```

In terms of the judgment from the
{ref "judgments"}[previous section], `Nat` is a type of level 0 and `U0` is
a type of level 1. There is no largest universe.

The hierarchy is there for a reason. If some universe were an element of
itself, it would be possible to construct an element of every type,
including the empty type `Absurd`. This is known as Girard's paradox.
With the rule Universe, no universe contains itself.

```tartlet (error := "types or values do not agree")
(the U0 U0)
```

The rules explain the message. By rule Ann, `U0` has to check against `U0`.
A universe has no checking rule, so rule Conv applies. The expression `U0`
synthesizes `U1`, and `U1` is not definitionally equal to the expected type
`U0`.

# One level for each type

Many type theories let a type of level $`i` also count as a type of every
higher level. Tartlet does not. A type is an element of exactly one
universe, the one it synthesizes.

```tartlet (error := "types or values do not agree")
(the U1 Nat)
```

`Nat` synthesizes `U0`. Rule Conv compares `U0` with the expected `U1`, and
two universes are definitionally equal only when their levels are the same.
For the same reason `U0` is an element of `U1` and of no other universe.

```tartlet (output := "(the U1 U0)")
(the U1 U0)
```

```tartlet (error := "types or values do not agree")
(the U2 U0)
```

No rule raises the level of a type, and the checker never tries a larger
universe because one is available.

# The level of a compound type

The types of the following sections are built from other types. The rule
for each of them computes its level from the levels of its parts, and the
sections on those types state the rules in full.

:::table +header
*
  * Type
  * Level
*
  * `Nat`, `Atom`, `Trivial`, `Absurd`
  * $`0`
*
  * $`\mathcal{U}_i`
  * $`i + 1`
*
  * $`\Pi(x:A).\,B` and $`\Sigma(x:A).\,B`, where $`A` has level $`i` and $`B` has level $`j`
  * $`\max(i, j)`
*
  * $`a =_A b`, where $`A` has level $`i`
  * $`i`
:::

```tartlet (output := "(the U0 (Pi ((x0 Nat)) Nat))\n(the U0 (= Nat 1 1))\n(the U1 (Pi ((x0 U0)) x0))\n(the U1 (= U0 Nat Nat))\n(the U2 (Sigma ((x0 Nat)) U1))")
(Pi ((n Nat)) Nat)
(= Nat 1 1)
(Pi ((A U0)) A)
(= U0 Nat Nat)
(Sigma ((n Nat)) U1)
```

The five results follow from the table.

* In `(Pi ((n Nat)) Nat)` both parts have level 0.
* `(= Nat 1 1)` has the level of `Nat`. The two sides of an equation do not
  enter into its level.
* In `(Pi ((A U0)) A)` the domain `U0` has level 1. The codomain is the
  variable `A`, which synthesizes its declared type `U0` and so has
  level 0. The maximum is 1.
* `(= U0 Nat Nat)` has the level of `U0`, which is 1.
* In `(Sigma ((n Nat)) U1)` the domain has level 0 and the codomain `U1`
  has level 2.

In every case the expression determines its level.

# Fixed levels

A definition is tied to the universes it names. The following identity
function works for every type of level 0.

```tartlet (name := identity) (output := "3")
(define id
  (the (Pi ((A U0)) (Pi ((x A)) A))
    (lambda (A) (lambda (x) x))))
(id Nat 3)
```

Its first argument has to be an element of `U0`. The universe `U0` is an
element of `U1`, so `id` cannot be applied to it.

```tartlet (after := identity) (error := "types or values do not agree")
(id U0 Nat)
```

The identity function for types of level 1 is a second definition.

```tartlet (output := "(the U0 Nat)")
(define id1
  (the (Pi ((A U1)) (Pi ((x A)) A))
    (lambda (A) (lambda (x) x))))
(id1 U0 Nat)
```

Since levels are exact, `id1` in turn does not accept `Nat` as its first
argument. Tartlet has no way to write one definition that works at every
level.
