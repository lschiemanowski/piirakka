import PiirakkaBook.Examples
import PiirakkaBook.Language.FirstSession

open Verso.Genre Manual
open PiirakkaBook

#doc (Manual) "Dependent functions" =>
%%%
tag := "functions"
%%%

The type `(Pi ((x A)) B)` is the type of functions that take an `x` of type
`A` and return an element of `B`. The function type is *dependent* because
`B` may mention `x`: the type of the result can vary with the argument.
When `B` does not mention `x`, this is the ordinary type of functions from
`A` to `B`.

# Function types

A function type is formed from a domain and a codomain.

$$`\frac{\Gamma \vdash A\;\mathsf{type}_i \qquad \Gamma, x:A \vdash B\;\mathsf{type}_j}{\Gamma \vdash \Pi(x:A).\,B \Rightarrow \mathcal{U}_{\max(i,j)}} \quad (\mathrm{Pi})`

The domain has to be a type. The codomain has to be a type in the context
extended by $`x : A`, which is what allows it to mention `x`. The level of
the function type is the larger of the two levels, as in the
{ref "universes"}[table of the previous section].

```tartlet (output := "(the U0 (Pi ((x0 Nat)) Nat))\n(the U0 (Pi ((x0 Nat)) (= Nat x0 x0)))\n(the U1 (Pi ((x0 U0)) (Pi ((x1 x0)) x0)))")
(Pi ((n Nat)) Nat)
(Pi ((n Nat)) (= Nat n n))
(Pi ((A U0)) (Pi ((x A)) A))
```

The second type is dependent. Its codomain `(= Nat n n)` is a different
type for each `n`. In the third, the domain of the inner function type is
the argument of the outer one.

Both premises ask for a type. A number is not one, whether it stands in the
domain or in the codomain.

```tartlet (error := "unexpected type or value")
(Pi ((n Nat)) n)
```

Here `n` synthesizes `Nat`, and `Nat` is not a universe.

# Functions

A `lambda` is checked against a function type.

$$`\frac{\Gamma, x:A \vdash t \Leftarrow B}{\Gamma \vdash \lambda x.\,t \Leftarrow \Pi(x:A).\,B} \quad (\mathrm{Lam})`

The parameter of a `lambda` carries no type. The expected type supplies
it: the body is checked in the context extended by $`x : A`, against the
codomain $`B`. This is why a `lambda` cannot synthesize.

The rule is written with one name $`x` for the parameter of the `lambda`
and for the parameter of the function type. In source the two names can
differ, and the checker identifies them.

```tartlet (output := "(the (Pi ((x0 Nat)) (= Nat x0 x0)) (lambda (x0) same))")
(the (Pi ((n Nat)) (= Nat n n))
  (lambda (m) same))
```

The body `same` is checked against `(= Nat m m)`.

A `lambda` is rejected when the expected type is not a function type, and
when its body does not check against the codomain.

```tartlet (error := "unexpected type or value")
(the Nat (lambda (n) n))
```

```tartlet (error := "types or values do not agree")
(the (Pi ((n Nat)) Atom) (lambda (n) n))
```

In the second example the body `n` synthesizes `Nat`, and rule Conv
compares that with the expected `Atom`.

# Application

An application synthesizes its type from the type of the function.

$$`\frac{\Gamma \vdash f \Rightarrow \Pi(x:A).\,B \qquad \Gamma \vdash u \Leftarrow A}{\Gamma \vdash f\,u \Rightarrow B[u/x]} \quad (\mathrm{App})`

The function has to synthesize, and its type has to be a function type.
The argument is then checked against the domain. The type of the
application is the codomain with the argument substituted for $`x`.

```tartlet (output := "(the (= Nat 3 3) same)")
(define refl-nat
  (the (Pi ((n Nat)) (= Nat n n))
    (lambda (n) same)))
(refl-nat 3)
```

The codomain of `refl-nat` is `(= Nat n n)`, so the application to `3` has
the type `(= Nat 3 3)`.

With several arguments the substitution happens one argument at a time.
The identity function of the {ref "universes"}[previous section] takes a
type and then an element of that type.

```tartlet (name := functions) (output := "(the (Pi ((x1 Nat)) Nat) (lambda (x1) x1))\n3")
(define id
  (the (Pi ((A U0)) (Pi ((x A)) A))
    (lambda (A) (lambda (x) x))))
(id Nat)
(id Nat 3)
```

By rule App, `(id Nat)` has the type `(Pi ((x A)) A)` with `Nat`
substituted for `A`. That type is the domain against which the next
argument is checked, so the second argument of `id` has to be an element of
the first.

```tartlet (after := functions) (error := "types or values do not agree")
(id Nat Nat)
```

Because the argument is checked, a constructor can be passed without an
annotation. The function is not checked but synthesized, so a `lambda` in
function position needs one.

```tartlet (error := "this expression needs a type annotation")
((lambda (n) (add1 n)) 2)
```

```tartlet (output := "3")
((the (Pi ((n Nat)) Nat) (lambda (n) (add1 n))) 2)
```

# Computation

Applying a `lambda` to an argument substitutes the argument for the
parameter in the body.

$$`(\lambda x.\,t)\,u \longmapsto t[u/x]`

Types compute by the same rule. A function may return a type, and its
application can then stand where a type is expected.

```tartlet (output := "(the U0 (Pi ((x1 Nat)) Nat))\n(the (Pi ((x1 Nat)) Nat) (lambda (x1) (add1 x1)))")
(define Endo
  (the (Pi ((A U0)) U0)
    (lambda (A) (Pi ((x A)) A))))
(Endo Nat)
(the (Endo Nat) (lambda (n) (add1 n)))
```

The expected type `(Endo Nat)` is not written as a function type. The
checker computes it first, obtains `(Pi ((x Nat)) Nat)`, and then applies
rule Lam.

A function of two arguments that is given one argument is a function of
the remaining one. Its normal form is a `lambda`, and the computation that
the first argument makes possible has been carried out inside it.

```tartlet (after := tour) (output := "(the (Pi ((x3 Nat)) Nat) (lambda (x3) (add1 (add1 x3))))")
(plus 2)
```

# Equality of functions

Two functions are definitionally equal when their normal forms agree, and
the normal form of a function is always a `lambda`. The first session
defined `add-two` directly and `plus` by induction. With the first summand
fixed at `2`, the two are equal.

```tartlet (after := tour) (output := "(the (= (Pi ((x3 Nat)) Nat) (lambda (x3) (add1 (add1 x3))) (lambda (x3) (add1 (add1 x3)))) same)")
(the (= (Pi ((n Nat)) Nat) add-two (plus 2)) same)
```

The printed type shows the two normal forms. With the summands in the other
order the induction is blocked on the variable, and the normal forms differ.

```tartlet (after := tour) (error := "types or values do not agree")
(the (= (Pi ((n Nat)) Nat) add-two (lambda (n) (plus n 2))) same)
```

A variable of function type has a `lambda` as its normal form too. For
`f` of type `(Pi ((n Nat)) Nat)` it is `(lambda (n) (f n))`. Consequently
every function is definitionally equal to the `lambda` that passes its
argument on.

$$`f \equiv \lambda x.\,f\,x : \Pi(x:A).\,B`

```tartlet (output := "")
(define eta
  (the (Pi ((f (Pi ((n Nat)) Nat)))
         (= (Pi ((n Nat)) Nat) f (lambda (n) (f n))))
    (lambda (f) same)))
```

The definition is accepted. A definition prints nothing, so there is no
output to show. The {ref "definitional-equality"}[section on normalization] explains how
normal forms of this kind are produced.
