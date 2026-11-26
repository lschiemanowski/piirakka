import PiirakkaBook.Examples
import PiirakkaBook.Language.FirstSession
import PiirakkaBook.Language.Naturals

open Verso.Genre Manual
open PiirakkaBook

#doc (Manual) "Equality and transport" =>
%%%
tag := "equality"
%%%

The type `(= A a b)` says that `a` and `b`, two elements of `A`, are equal.
An element of the type is a proof of that statement.

This is the second notion of equality in the chapter. Definitional
equality is a judgment. The checker decides it by computing, and it cannot
be assumed or proved inside the language. An equality type is a type like
any other. It can be the type of a parameter, it can be proved by
induction, and its proofs can be passed to functions. This section is about
the relation between the two.

# Equality types

An equality type is formed from a type and two of its elements.

$$`\frac{\Gamma \vdash A\;\mathsf{type}_i \qquad \Gamma \vdash a \Leftarrow A \qquad \Gamma \vdash b \Leftarrow A}{\Gamma \vdash a =_A b \Rightarrow \mathcal{U}_i} \quad (\mathrm{Eq})`

The rule asks for nothing more. The two sides do not have to be equal for
the type to exist. A false equation is a type without elements.

```tartlet (output := "(the U0 (= Nat 1 2))\n(the U1 (= U0 Nat Nat))")
(= Nat 1 2)
(= U0 Nat Nat)
```

Both sides are checked against `A`.

```tartlet (error := "types or values do not agree")
(= Nat 1 Nat)
```

# The constructor

The single constructor `same` proves an equation whose two sides are
definitionally equal.

$$`\frac{\Gamma \vdash a \equiv b : A}{\Gamma \vdash \mathsf{same} \Leftarrow a =_A b} \quad (\mathrm{Same})`

`same` has no operands. The expected type supplies both sides, and the
checker computes and compares them.

```tartlet (after := tour) (output := "(the (= Nat 4 4) same)")
(the (= Nat (plus 2 2) 4) same)
```

```tartlet (error := "types or values do not agree")
(the (= Nat 1 2) same)
```

The rule connects the two notions of equality in one direction: whatever is
definitionally equal is provably equal, by `same`. The other direction
fails. The first session proved that `(plus 1 n)` equals `(add1 n)` for
every `n` with `same`. The same attempt for `(plus n 1)` is rejected.

```tartlet (after := tour) (error := "types or values do not agree")
(the (Pi ((n Nat)) (= Nat (plus n 1) (add1 n)))
  (lambda (n) same))
```

The equation holds for every numeral. But `plus` takes apart its first
argument, and with a variable there the computation is blocked, as the
{ref "naturals"}[section on natural numbers] showed. The two sides have
different normal forms, so rule Same does not apply. The statement is true
and needs a proof that is not `same`. The end of this section gives it.

An assumption does not help rule Same either. Given a proof `p` that `a`
equals `b`, the two are still not definitionally equal.

```tartlet (error := "types or values do not agree")
(the (Pi ((a Nat)) (Pi ((b Nat)) (Pi ((p (= Nat a b))) (= Nat a b))))
  (lambda (a) (lambda (b) (lambda (p) same))))
```

The body that works here is `p` itself.

# Transport

So far a proof of an equation can be written down, with `same`, and it can
be passed around. Nothing yet makes use of one. The last example showed
that the checker ignores an equation it has merely been given. With a proof
`p` that `a` equals `b` in scope, it still treats `a` and `b` as different,
and an element of a type that mentions `a` is not accepted where the same
type with `b` is expected.

The eliminator `replace` is the way to use such a proof. Everything that is
done with equations beyond `same` is built on it, including the proof that
`(plus n 1)` equals `(add1 n)` at the end of this section.

If `p` proves that `a` equals `b`, then `(replace p M v)` rewrites `a` to
`b` in the type of `v`. Its three operands are the following.

* The proof `p` of an equation `(= A a b)`.
* The motive `M`, a function from `A` to types. It is best read as a type
  with a hole. For each `x` it gives a type $`M(x)`, and the hole marks the
  places where `a` is to be exchanged for `b`.
* The base `v`, an element of $`M(a)`: the type with `a` in the hole.

The whole expression is an element of $`M(b)`, the type with `b` in the
hole. The base itself keeps its type. It is the `replace` around it that
has the new one.

For a first example, recall from the
{ref "dependent-motives"}[section on natural numbers] that `(Tuple n)` is
the type of tuples of `n` numbers. A tuple of length `a` is a tuple of
length `b` when `a` equals `b`. The hole is the length, so the motive is
`Tuple` itself.

```tartlet (after := tuple) (name := equality) (output := "")
(define retuple
  (the (Pi ((a Nat))
         (Pi ((b Nat))
           (Pi ((p (= Nat a b)))
             (Pi ((t (Tuple a)))
               (Tuple b)))))
    (lambda (a)
      (lambda (b)
        (lambda (p)
          (lambda (t)
            (replace p Tuple t)))))))
```

The definition is accepted. The parameter `t` has the type `(Tuple a)`, and
`(replace p Tuple t)` has the type `(Tuple b)`. The body `t` alone would be
rejected, because `(Tuple a)` and `(Tuple b)` have different normal forms.

The rule states the same thing.

$$`\frac{\begin{gathered}\Gamma \vdash p \Rightarrow a =_A b \qquad \Gamma \vdash M\;\mathsf{family}_i(A) \\ \Gamma \vdash v \Leftarrow M(a)\end{gathered}}{\Gamma \vdash \mathsf{replace}(p;M;v) \Rightarrow M(b)} \quad (\mathrm{Replace})`

The premise on the motive is the
{ref "motive-universe"}[family judgment] that `ind-Nat` uses for its
motive.

The proof has to synthesize, because the rule reads the two sides off its
type. A variable such as `p` does. A literal `same` in that position would
need an annotation.

```tartlet (error := "this expression needs a type annotation")
(replace same (lambda (x) Nat) 1)
```

# Rewriting an equation

An equation is a type, so the hole of a motive can lie inside an equation.
This gives a way to prove new equations from a given one.

* Write down an equation that `same` proves.
* Rewrite one of its sides with `replace`.

The following function turns a proof that `a` equals `b` into a proof that
their successors are equal.

```tartlet (after := equality) (name := equality) (output := "(the (= Nat 3 3) same)")
(define cong-add1
  (the (Pi ((a Nat))
         (Pi ((b Nat))
           (Pi ((p (= Nat a b)))
             (= Nat (add1 a) (add1 b)))))
    (lambda (a)
      (lambda (b)
        (lambda (p)
          (replace p
            (lambda (x) (= Nat (add1 a) (add1 x)))
            same))))))
(cong-add1 2 2 same)
```

The equation to start from has `(add1 a)` on both sides. The motive puts
the hole in its right side.

:::table +header
*
  * The motive at
  * is the type
*
  * `x`
  * `(= Nat (add1 a) (add1 x))`
*
  * `a`, for the base
  * `(= Nat (add1 a) (add1 a))`, which `same` proves
*
  * `b`, for the result
  * `(= Nat (add1 a) (add1 b))`
:::

The last line is the codomain that the type of `cong-add1` announces. The
example also shows why the motive has to be written out. The starting
equation mentions `a` twice, and only the second occurrence is to be
rewritten.

Other facts about equality are proved by the same two steps. For symmetry,
the motive at `x` is `(= Nat x a)` and the base is `same`, which turns a
proof that `a` equals `b` into a proof that `b` equals `a`. For
transitivity, given proofs that `a` equals `b` and that `b` equals `c`, the
motive at `x` is `(= Nat a x)`. The base is the first proof, and the
rewriting uses the second.

# Computation

Transport along `same` returns the base.

$$`\mathsf{replace}(\mathsf{same};M;v) \longmapsto v`

In `(cong-add1 2 2 same)` above, the last argument is checked against
`(= Nat 2 2)`. The `replace` in the body then finds `same` as its proof and
computes to its base, which is the `same` in the printed result.

When the proof is a variable, `replace` does not compute, in the same way
as `ind-Nat` does not compute on a variable. There is no computation rule
for an unknown proof.

# A proof by induction

The equation that `same` could not prove follows by induction on `n`.

```tartlet (after := equality) (name := equality) (output := "(the (= Nat 4 4) same)")
(define plus-one
  (the (Pi ((n Nat)) (= Nat (plus n 1) (add1 n)))
    (lambda (n)
      (ind-Nat n
        (lambda (k) (= Nat (plus k 1) (add1 k)))
        same
        (lambda (k)
          (lambda (ih)
            (cong-add1 (plus k 1) (add1 k) ih)))))))
(plus-one 3)
```

The motive is the statement to be proved, as a family over `k`.

* The base is a proof of `(= Nat (plus 0 1) 1)`. Here the first summand is
  a numeral, both sides compute to `1`, and `same` is accepted.
* In the step, the induction hypothesis `ih` proves that `(plus k 1)`
  equals `(add1 k)`. The step has to prove
  `(= Nat (plus (add1 k) 1) (add1 (add1 k)))`. Its left side computes to
  `(add1 (plus k 1))`, because the first summand is now a successor. So
  what remains is to add a successor to both sides of the induction
  hypothesis, and `cong-add1` does that.

For a numeral the proof computes. The induction runs, every `replace`
finds `same`, and the result for `3` is `same` at the type `(= Nat 4 4)`.

The two equations of this chapter now both have proofs, of different
kinds. That `(plus 1 n)` equals `(add1 n)` is a definitional equality, and
the checker uses it by itself whenever it compares types. That `(plus n 1)`
equals `(add1 n)` is a theorem. The checker does not use it by itself. A
tuple of length `(plus n 1)` is not accepted as a tuple of length
`(add1 n)`.

```tartlet (after := equality) (error := "types or values do not agree")
(the (Pi ((n Nat)) (Pi ((t (Tuple (plus n 1)))) (Tuple (add1 n))))
  (lambda (n) (lambda (t) t)))
```

A `replace` along the theorem says where it is to be used.

```tartlet (after := equality) (output := "")
(define shift
  (the (Pi ((n Nat)) (Pi ((t (Tuple (plus n 1)))) (Tuple (add1 n))))
    (lambda (n)
      (lambda (t)
        (replace (plus-one n) Tuple t)))))
```

This definition is accepted. The proof `(plus-one n)` rewrites the length
`(plus n 1)` to `(add1 n)`, and the motive `Tuple` says that the length is
what is rewritten.
