import PiirakkaBook.Examples

open Verso.Genre Manual
open PiirakkaBook

#doc (Manual) "Trivial, Absurd, and atoms" =>
%%%
tag := "trivial-absurd-atoms"
%%%

Three small types remain. `Trivial` has one element, `Absurd` has none, and
`Atom` is a type of symbols. All three are elements of `U0` by the rule
Primitive of the {ref "universes"}[section on universes].

# Trivial

The type `Trivial` has the single constructor `sole`.

$$`\frac{}{\Gamma \vdash \mathsf{sole} \Leftarrow \mathsf{Trivial}} \quad (\mathrm{Sole})`

```tartlet (output := "(the Trivial sole)")
(the Trivial sole)
```

An element of `Trivial` carries no information, and there is no eliminator
for it. The type is useful where some type is required and nothing needs to
be said: as the end of a tuple, as in the
{ref "dependent-motives"}[family `Tuple`], or as a statement that holds
without evidence.

Since there is only one element, every expression of type `Trivial` is
definitionally equal to `sole`. This includes a variable.

$$`t \equiv \mathsf{sole} : \mathsf{Trivial}`

```tartlet (output := "(the (Pi ((x0 Trivial)) (= Trivial sole sole)) (lambda (x0) same))")
(the (Pi ((x Trivial)) (= Trivial x sole))
  (lambda (x) same))
```

The printed type shows the reason. The normal form of the variable `x` at
the type `Trivial` is `sole`.

# Absurd

The type `Absurd` has no constructor. Read as a statement, it is the one
that is false. Its eliminator expresses that anything follows from it.

$$`\frac{\Gamma \vdash p \Leftarrow \mathsf{Absurd} \qquad \Gamma \vdash A\;\mathsf{type}_i}{\Gamma \vdash \mathsf{ind\text{-}Absurd}(p;A) \Rightarrow A} \quad (\mathrm{Ind\text{-}Absurd})`

Given an element `p` of `Absurd` and any type `A`, the expression
`(ind-Absurd p A)` is an element of `A`. The second operand is a type and
not a motive, because there is nothing for a result type to depend on. It
may be a type of any level.

```tartlet (output := "(the (Pi ((x0 Absurd)) (= Nat 0 1)) (lambda (x0) (ind-Absurd (the Absurd x0) (= Nat 0 1))))")
(the (Pi ((x Absurd)) (= Nat 0 1))
  (lambda (x) (ind-Absurd x (= Nat 0 1))))
```

This function proves that `0` equals `1`, once it is given an element of
`Absurd`. No such element can be written down, so the function can never be
applied to a closed argument.

`ind-Absurd` has no computation rule. A computation rule says what an
eliminator does with a constructor, and `Absurd` has none. The eliminator
stays in the normal form, as the result above shows. The printer writes
its first operand with an annotation, `(the Absurd x0)`.

Any two elements of `Absurd` are definitionally equal.

$$`t \equiv u : \mathsf{Absurd}`

```tartlet (output := "(the (Pi ((x0 Absurd)) (Pi ((x1 Absurd)) (= Absurd (the Absurd x0) (the Absurd x1)))) (lambda (x0) (lambda (x1) same)))")
(the (Pi ((x Absurd)) (Pi ((y Absurd)) (= Absurd x y)))
  (lambda (x) (lambda (y) same)))
```

Here the two sides are different variables, and `same` is accepted all the
same. Normal forms of type `Absurd` carry the annotation seen above, and
two normal forms with that annotation always count as equal. The
{ref "definitional-equality"}[section on normalization] states this rule.

# Statements that are false

A function into `Absurd` proves that its domain is empty. The type
`(Pi ((x A)) Absurd)` therefore says that `A` does not hold.

As an example we prove that `0` does not equal `1`. The proof is a function
that takes a proof `p` of `(= Nat 0 1)` and returns an element of `Absurd`.
Such an element cannot be written down directly. The one thing that can be
done with `p` is a `replace`, which rewrites `0` to `1` in a type. So the
plan is to find a type with a hole that has an element when the hole holds
`0` and that is `Absurd` when it holds `1`. If `0` and `1` were equal,
whatever is true of `0` would be true of `1`.

A type of this kind has to tell `zero` from a successor. Induction can
compute a type, as it did for the
{ref "dependent-motives"}[family `Tuple`].

```tartlet (name := iszero) (output := "(the U0 Trivial)\n(the U0 Absurd)")
(define IsZero
  (the (Pi ((n Nat)) U0)
    (lambda (n)
      (ind-Nat n
        (lambda (k) U0)
        Trivial
        (lambda (k) (lambda (T) Absurd))))))
(IsZero 0)
(IsZero 1)
```

The base `Trivial` is the result for `zero`. The step ignores both of its
arguments and returns `Absurd` for every successor. Read as a statement,
`(IsZero n)` says that `n` is zero. It holds without evidence at `0` and is
false everywhere else.

With `IsZero` as the motive, the proof is a single `replace`.

```tartlet (after := iszero) (output := "")
(define zero-not-one
  (the (Pi ((p (= Nat 0 1))) Absurd)
    (lambda (p)
      (replace p IsZero sole))))
```

The definition is accepted. The two sides of the equation `p` are `0` and
`1`, so rule Replace asks for the following.

:::table +header
*
  * The motive at
  * is the type
*
  * `0`, for the base
  * `(IsZero 0)`, which computes to `Trivial`. `sole` is an element of it.
*
  * `1`, for the result
  * `(IsZero 1)`, which computes to `Absurd`
:::

The result of the `replace` has the type `Absurd`, which is the codomain
of `zero-not-one`.

No closed expression has the type `Absurd`. This is not a rule of the
language. It is a theorem about it, and a later chapter states and proves
it. Together with `zero-not-one` it implies that there is no closed proof
of `(= Nat 0 1)`, since applying the function to one would give a closed
element of `Absurd`.

So `zero-not-one` is never applied to a closed argument. Inside its body
`p` is a variable and the `replace` is blocked. The definition establishes
a fact and computes nothing.

# Atoms

An atom is a symbol. It is written with a quote mark, and `'pie` is short
for `(quote pie)`.

$$`\frac{}{\Gamma \vdash \mathsf{quote}(a) \Leftarrow \mathsf{Atom}} \quad (\mathrm{Quote})`

```tartlet (output := "(the Atom (quote pie))\n(the (Sigma ((x0 Atom)) Nat) (cons (quote age) 42))")
(the Atom 'pie)
(the (Sigma ((label Atom)) Nat) (cons 'age 42))
```

A quoted symbol is a constructor and has a checking rule only.

```tartlet (error := "this expression needs a type annotation")
'pie
```

Two atoms are definitionally equal when they are the same symbol.

```tartlet (output := "(the (= Atom (quote apple) (quote apple)) same)")
(the (= Atom 'apple 'apple) same)
```

```tartlet (error := "types or values do not agree")
(the (= Atom 'apple 'pear) same)
```

`Atom` has no eliminator. A program can pass atoms around and store them in
pairs, and it cannot inspect one or choose between cases depending on it.
