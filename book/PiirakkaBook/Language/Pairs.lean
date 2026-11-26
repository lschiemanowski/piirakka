import PiirakkaBook.Examples
import PiirakkaBook.Language.FirstSession

open Verso.Genre Manual
open PiirakkaBook

#doc (Manual) "Dependent pairs" =>
%%%
tag := "pairs"
%%%

The type `(Sigma ((x A)) B)` is the type of pairs whose first component is
an `x` of type `A` and whose second component is an element of `B`. As with
functions, `B` may mention `x`, so the type of the second component can
depend on the first. When `B` does not mention `x`, this is the ordinary
type of pairs of an `A` and a `B`.

# Pair types

The rule for the type is the rule for function types with `Sigma` in the
place of `Pi`.

$$`\frac{\Gamma \vdash A\;\mathsf{type}_i \qquad \Gamma, x:A \vdash B\;\mathsf{type}_j}{\Gamma \vdash \Sigma(x:A).\,B \Rightarrow \mathcal{U}_{\max(i,j)}} \quad (\mathrm{Sigma})`

```tartlet (after := tour) (output := "(the U0 (Sigma ((x3 Nat)) Nat))\n(the U0 (Sigma ((x3 Nat)) (= Nat (add1 (add1 x3)) 5)))\n(the U1 (Sigma ((x3 U0)) x3))")
(Sigma ((n Nat)) Nat)
(Sigma ((n Nat)) (= Nat (plus 2 n) 5))
(Sigma ((A U0)) A)
```

The first is the type of pairs of two numbers. An element of the second is
a number `n` together with a proof that `(plus 2 n)` equals `5`. An element
of the third is a type together with one of its elements. That type
mentions `U0` and so has level 1.

# Pairs

A pair is written with `cons` and checked against a pair type.

$$`\frac{\Gamma \vdash a \Leftarrow A \qquad \Gamma \vdash d \Leftarrow B[a/x]}{\Gamma \vdash \langle a,d\rangle \Leftarrow \Sigma(x:A).\,B} \quad (\mathrm{Pair})`

The first component is checked against $`A`. The second is checked against
$`B` with the first component substituted for $`x`.

```tartlet (output := "(the (Sigma ((x0 Nat)) Nat) (cons 1 2))")
(the (Sigma ((n Nat)) Nat) (cons 1 2))
```

In a dependent pair type, the first component decides what the second has
to be.

```tartlet (after := tour) (output := "(the (Sigma ((x3 Nat)) (= Nat (add1 (add1 x3)) 5)) (cons 3 same))")
(the (Sigma ((n Nat)) (= Nat (plus 2 n) 5))
  (cons 3 same))
```

With `3` as first component, `same` is checked against
`(= Nat (plus 2 3) 5)`. Both sides compute to `5`, so it is accepted. With
`4` the equation would be `(= Nat 6 5)`.

```tartlet (after := tour) (error := "types or values do not agree")
(the (Sigma ((n Nat)) (= Nat (plus 2 n) 5))
  (cons 4 same))
```

A pair type of this kind reads as a statement that something exists: there
is an `n` such that `(plus 2 n)` equals `5`. A pair is the evidence for it,
consisting of the number and the proof. The function type played the
corresponding part for statements about every `n`.

The first component can be a type as well.

```tartlet (output := "(the (Sigma ((x0 U0)) x0) (cons Nat 3))")
(the (Sigma ((A U0)) A) (cons Nat 3))
```

```tartlet (error := "types or values do not agree")
(the (Sigma ((A U0)) A) (cons Atom 3))
```

In the rejected pair the second component has to be an element of `Atom`,
and `3` synthesizes `Nat`.

A `cons` has no synthesis rule. Even when both components synthesize, many
pair types fit. Any $`B` will do that computes to the type of the second
component once the first component is substituted for $`x`.

```tartlet (error := "this expression needs a type annotation")
(cons 1 2)
```

# Projections

The eliminators `car` and `cdr` return the two components.

$$`\frac{\Gamma \vdash p \Rightarrow \Sigma(x:A).\,B}{\Gamma \vdash \mathsf{car}(p) \Rightarrow A} \quad (\mathrm{Car}) \qquad\qquad \frac{\Gamma \vdash p \Rightarrow \Sigma(x:A).\,B}{\Gamma \vdash \mathsf{cdr}(p) \Rightarrow B[\mathsf{car}(p)/x]} \quad (\mathrm{Cdr})`

The pair has to synthesize, and its type has to be a pair type. The type of
the second projection is $`B` with the first projection substituted for
$`x`.

```tartlet (after := tour) (output := "3\n(the (= Nat 5 5) same)")
(define solution
  (the (Sigma ((n Nat)) (= Nat (plus 2 n) 5))
    (cons 3 same)))
(car solution)
(cdr solution)
```

By rule Cdr, `(cdr solution)` has the type
`(= Nat (plus 2 (car solution)) 5)`. That type computes to `(= Nat 5 5)`,
which is what the result shows.

Because the pair is synthesized, a `cons` directly under a projection needs
an annotation.

```tartlet (error := "this expression needs a type annotation")
(car (cons 1 2))
```

# Computation

A projection of a pair computes to the corresponding component.

$$`\begin{aligned}\mathsf{car}(\langle a,d\rangle) &\longmapsto a \\ \mathsf{cdr}(\langle a,d\rangle) &\longmapsto d\end{aligned}`

These rules are used in types as soon as a type mentions a projection.
The following function returns the second component of a pair of a type
and an element.

```tartlet (output := "3")
(define second-of
  (the (Pi ((p (Sigma ((A U0)) A))) (car p))
    (lambda (p) (cdr p))))
(second-of (cons Nat 3))
```

Its result type is `(car p)`: the type of the second component is the first
component. Inside the definition `p` is a variable, and `(car p)` does not
compute. Rule Cdr gives `(cdr p)` exactly that type, so the body is
accepted. In the application, rule App substitutes the pair for `p`. The
result type becomes `(car (cons Nat 3))`, which computes to `Nat`.

The argument `(cons Nat 3)` needs no annotation, because rule App checks it
against the domain of `second-of`.

# Equality of pairs

Two pairs are definitionally equal when their normal forms agree, and the
normal form of a pair is always a `cons`. For a variable `p` of a pair type
it is `(cons (car p) (cdr p))`. Every pair is therefore definitionally
equal to the pair of its projections.

$$`p \equiv \langle\mathsf{car}(p),\mathsf{cdr}(p)\rangle : \Sigma(x:A).\,B`

```tartlet (output := "")
(define eta
  (the (Pi ((p (Sigma ((n Nat)) Nat)))
         (= (Sigma ((n Nat)) Nat) p (cons (car p) (cdr p))))
    (lambda (p) same)))
```

The definition is accepted. As for functions, the
{ref "definitional-equality"}[section on normalization] explains where
these normal forms come from.
