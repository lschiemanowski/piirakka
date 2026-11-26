import PiirakkaBook.Examples
import PiirakkaBook.Language.FirstSession

open Verso.Genre Manual
open PiirakkaBook

#doc (Manual) "Division by two" =>
%%%
tag := "division-by-two"
%%%

This last section puts the chapter to work on one program. The program
divides a number by two. For every `n` it returns a quotient `q` and a
remainder `r`, together with a proof that `r` is less than `2` and a proof
that `n` equals `2q + r`. A function with this type cannot return a wrong
answer, because the type says what a right answer is.

The program is the file `examples/division-by-two.tartlet` in the
repository. That file begins with the definitions of `add-two`, `plus`, and
`double` from the {ref "first-session"}[first session], and the blocks
below continue from there.

# The statement

The first step is to say what the function should return, as a type. It
needs the relation "less than", which is not built in. A number `a` is less
than `b` when some number can be added to `a + 1` to reach `b`.

```tartlet (after := tour) (name := division) (output := "(the (Sigma ((x4 Nat)) (= Nat (add1 (add1 x4)) 2)) (cons 0 same))")
(define Less
  (the (Pi ((a Nat)) (Pi ((b Nat)) U0))
    (lambda (a)
      (lambda (b)
        (Sigma ((gap Nat)) (= Nat (plus a (add1 gap)) b))))))
(the (Less 1 2) (cons 0 same))
```

`(Less a b)` is a pair type in the "there is" reading of the
{ref "pairs"}[section on pairs]: there is a `gap` with `a + (gap + 1) = b`.
The proof that `1` is less than `2` is the gap `0`, with `same` for the
equation `1 + 1 = 2`.

The result type of the division collects four things.

```tartlet (after := division) (name := division) (output := "")
(define DivisionByTwo
  (the (Pi ((n Nat)) U0)
    (lambda (n)
      (Sigma ((q Nat))
        (Sigma ((r Nat))
          (Sigma ((bound (Less r 2)))
            (= Nat n (plus (double q) r))))))))
```

An element of `(DivisionByTwo n)` is a quotient `q`, a remainder `r`, a
proof `bound` that `r` is less than `2`, and a proof that `n` equals
`(plus (double q) r)`. Tartlet has pairs only, so the four components are
nested: `(cons q (cons r (cons bound proof)))`.

# One case by hand

For a particular number an element of this type can be written down
directly.

```tartlet (after := division) (output := "2\n1")
(define five
  (the (DivisionByTwo 5)
    (cons 2 (cons 1 (cons (cons 0 same) same)))))
(car five)
(car (cdr five))
```

The quotient is `2` and the remainder is `1`. The bound is the proof from
above that `1` is less than `2`. The last component is `same`, checked
against `(= Nat 5 (plus (double 2) 1))`. Everything in that equation is a
numeral, so both sides compute to `5`.

A wrong answer does not check. With the remainder `0` the last equation
would be `5 = 4`.

```tartlet (after := division) (error := "types or values do not agree")
(the (DivisionByTwo 5)
  (cons 2 (cons 0 (cons (cons 1 same) same))))
```

For a numeral, then, the proofs are all `same`. The work lies in giving an
answer for every `n`, where `n` is a variable and the equations no longer
compute to the end.

# From n to n + 2

The idea of the general construction is that dividing `n + 2` is easy once
`n` has been divided. The quotient grows by one and the remainder stays.

```tartlet (after := division) (name := division) (output := "")
(define advance
  (the (Pi ((n Nat))
         (Pi ((division (DivisionByTwo n))) (DivisionByTwo (add-two n))))
    (lambda (n)
      (lambda (division)
        (cons (add1 (car division))
          (cons (car (cdr division))
            (cons (car (cdr (cdr division)))
              (replace (cdr (cdr (cdr division)))
                (lambda (m) (= Nat (add-two n) (add-two m)))
                same))))))))
```

Write `q` and `r` for the quotient and remainder in `division`. The first
three components of the result are `(add1 q)`, then `r`, then the old
bound, which is still a proof that `r` is less than `2`.

The fourth component has to prove the new equation,
`(= Nat (add-two n) (plus (double (add1 q)) r))`. What is at hand is the
old one, `(= Nat n (plus (double q) r))`. This is the situation of the
{ref "equality"}[section on equality]: start from an equation that `same`
proves and rewrite one side.

:::table +header
*
  * The motive at
  * is the type
*
  * `m`
  * `(= Nat (add-two n) (add-two m))`
*
  * `n`, for the base
  * `(= Nat (add-two n) (add-two n))`, which `same` proves
*
  * `(plus (double q) r)`, for the result
  * `(= Nat (add-two n) (add-two (plus (double q) r)))`
:::

The result of the `replace` is not literally the equation that is needed.
Its right side is `(add-two (plus (double q) r))`, and the needed right
side is `(plus (double (add1 q)) r)`. The two are definitionally equal, and
the checker finds that out by computing.

* `(double (add1 q))` takes one step of its induction and becomes
  `(add-two (double q))`, which is two successors on `(double q)`.
* `plus` takes apart its first argument. With two successors in front, it
  takes two steps and moves both to the outside.
* The right side has become `(add1 (add1 (plus (double q) r)))`, which is
  also what `(add-two (plus (double q) r))` computes to.

At that point both computations stop, because `q` and `r` are unknown, and
they have stopped at the same normal form. This is the reason `plus` was
defined by induction on its first argument. Had it taken apart the second
argument, this step would not compute, and the program would need a
separate proof for it.

# Induction in steps of two

`advance` goes from `n` to `n + 2`, and `ind-Nat` goes from `k` to
`k + 1`. To bridge the difference, the induction carries two answers at a
time: the one for `n` and the one for `n + 1`.

```tartlet (after := division) (name := division) (output := "")
(define Consecutive
  (the (Pi ((n Nat)) U0)
    (lambda (n)
      (Sigma ((at-n (DivisionByTwo n))) (DivisionByTwo (add1 n))))))
```

```tartlet (after := division) (name := division) (output := "")
(define divide-by-two
  (the (Pi ((n Nat)) (DivisionByTwo n))
    (lambda (n)
      (car
        (ind-Nat n Consecutive
          (cons (cons zero (cons zero (cons (cons 1 same) same)))
                (cons zero (cons 1    (cons (cons zero same) same))))
          (lambda (k)
            (lambda (answers)
              (cons (cdr answers) (advance k (car answers))))))))))
```

The motive is `Consecutive`, so this is an induction whose result type
depends on the target, as in the
{ref "dependent-motives"}[section on natural numbers].

* The base is an element of `(Consecutive 0)`: the answers for `0` and for
  `1`, written by hand as in the case of `5` above. Zero is `2 * 0 + 0`,
  and one is `2 * 0 + 1`.
* The step receives `answers`, the answers for `k` and `k + 1`, and has to
  return the answers for `k + 1` and `k + 2`. The first is `(cdr answers)`,
  which it already has. The second is `advance` applied to the answer for
  `k`.
* The induction returns both answers for `n`, and the `car` around it
  keeps the one for `n`.

The types fit by computation once more. `advance` returns a
`(DivisionByTwo (add-two k))`, and the step has to return a
`(DivisionByTwo (add1 (add1 k)))`.

# Running it

```tartlet (after := division) (output := "3\n0\n3\n1")
(car (divide-by-two 6))
(car (cdr (divide-by-two 6)))
(car (divide-by-two 7))
(car (cdr (divide-by-two 7)))
```

Six is `2 * 3 + 0` and seven is `2 * 3 + 1`. The proofs are computed along
with the numbers.

```tartlet (after := division) (output := "(the (= Nat 7 7) same)")
(cdr (cdr (cdr (divide-by-two 7))))
```

For the numeral `7` the induction runs to its end. Every `replace` that
`advance` contributed finds `same` as its proof and returns its base, and
what remains is `same` at the type `(= Nat 7 7)`.

Looking back, each part of the program used one part of this chapter.

* The specification is a type, built from pair types and equality types.
* For a numeral, the checker proves the equations by computing both sides.
* The general case is an induction with a motive that depends on the
  target.
* The one equation that has to be carried from `n` to `n + 2` is carried
  by `replace`.
* Definitional equality does the arithmetic in between. No step of the
  program says that `2 * (q + 1) + r` is `(2 * q + r) + 2`.

The checker has verified the claim for every `n`, and not for the two
inputs that were run. What that guarantee rests on is the subject of the
chapters that follow.
