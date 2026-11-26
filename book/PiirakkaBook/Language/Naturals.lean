import PiirakkaBook.Examples
import PiirakkaBook.Language.FirstSession

open Verso.Genre Manual
open PiirakkaBook

#doc (Manual) "Natural numbers and induction" =>
%%%
tag := "naturals"
%%%

`Nat` is the type of natural numbers, with the constructors `zero` and
`add1` and the eliminator `ind-Nat`. The {ref "first-session"}[first session]
used all three informally. This section gives their rules and then turns to
what the first session left out: motives that are not constant.

# Constructors

The type `Nat` synthesizes the universe `U0`. Its constructors have checking
rules only.

$$`\frac{}{\Gamma \vdash \mathsf{zero} \Leftarrow \mathsf{Nat}} \quad (\mathrm{Zero}) \qquad\qquad \frac{\Gamma \vdash n \Leftarrow \mathsf{Nat}}{\Gamma \vdash \mathsf{add1}(n) \Leftarrow \mathsf{Nat}} \quad (\mathrm{Add1})`

This is why the first session had to write `(the Nat (add1 2))` where
`(add1 2)` was rejected. A top-level expression has to synthesize its type,
and no rule synthesizes a type for `add1`. Under the annotation, rule Add1
applies and checks `2` against `Nat`. The numeral itself synthesizes,
because the reader expands it to an annotated chain of constructors.

# Induction

The eliminator `(ind-Nat n M b s)` has four operands: the *target* `n`, the
*motive* `M`, the *base* `b`, and the *step* `s`. In the first session the
motive was always `(lambda (k) Nat)`. In general it is a family of types
indexed by `Nat`, so the type of the result may depend on the target. Write
$`M(n)` for the type obtained by applying the motive to $`n` and computing.
The step has to work for every $`k`, which gives it the type

$$`\operatorname{Step}(M) = \Pi(k:\mathsf{Nat}).\,\Pi(\mathit{ih}:M(k)).\,M(\mathsf{add1}(k)).`

The second parameter is the *induction hypothesis*. With this abbreviation
the rule for `ind-Nat` is

$$`\frac{\begin{gathered}\Gamma \vdash n \Leftarrow \mathsf{Nat} \qquad \Gamma \vdash M\;\mathsf{family}_i(\mathsf{Nat}) \\ \Gamma \vdash b \Leftarrow M(\mathsf{zero}) \qquad \Gamma \vdash s \Leftarrow \operatorname{Step}(M)\end{gathered}}{\Gamma \vdash \mathsf{ind\text{-}Nat}(n;M;b;s) \Rightarrow M(n)} \quad (\mathrm{Ind\text{-}Nat})`

The target, the base, and the step are checked, so constructors and lambdas
can be written there without annotations. The whole expression synthesizes,
so it can stand at the top level. The premise
$`M\;\mathsf{family}_i(\mathsf{Nat})` requires the motive to be a family of
types over `Nat`. The {ref "motive-universe"}[last part of this section]
explains it.

The types $`M(\mathsf{zero})` and $`M(n)` are computed. With the motive
`(lambda (k) Nat)`, the checker applies the motive to `zero`, obtains `Nat`,
and checks the base against `Nat`. It never compares the unevaluated
application `((lambda (k) Nat) zero)` with another type.

A step always takes both arguments, including when it ignores one of them.
The following step has a single parameter, so its body `(add1 k)` is checked
against a function type and fails.

```tartlet (error := "unexpected type or value")
(ind-Nat 2 (lambda (k) Nat) zero (lambda (k) (add1 k)))
```

# Computation

Induction computes when its target is a constructor.

$$`\begin{aligned}\mathsf{ind\text{-}Nat}(\mathsf{zero};M;b;s) &\longmapsto b \\ \mathsf{ind\text{-}Nat}(\mathsf{add1}(n);M;b;s) &\longmapsto s\;n\;(\mathsf{ind\text{-}Nat}(n;M;b;s))\end{aligned}`

The motive takes no part in computation. It is needed for typing alone.
Take `double` from the first session. Its base is `zero`, and its step adds
two to the result for the predecessor. Write $`D(n)` for its induction with
target $`n`.

$$`\begin{aligned}D(2) &\longmapsto \mathsf{add1}(\mathsf{add1}(D(1))) \\ &\longmapsto \mathsf{add1}(\mathsf{add1}(\mathsf{add1}(\mathsf{add1}(D(0))))) \\ &\longmapsto \mathsf{add1}(\mathsf{add1}(\mathsf{add1}(\mathsf{add1}(\mathsf{zero}))))\end{aligned}`

```tartlet (after := tour) (output := "4")
(double 2)
```

The first argument of the step is the predecessor of the number being
handled. A step that returns it and ignores the induction hypothesis
computes the predecessor function.

```tartlet (output := "4")
(ind-Nat 5 (lambda (k) Nat) zero (lambda (k) (lambda (ih) k)))
```

# Unknown targets

The checker computes while it compares types, and it computes under binders.
There the target can be a variable or a successor of a variable. The
function `plus` from the first session takes apart its first summand, and
it shows both cases. When the first summand is a numeral, the induction
runs to its end with the second summand still unknown.

```tartlet (after := tour) (output := "(the (Pi ((x3 Nat)) Nat) (lambda (x3) (add1 x3)))")
(the (Pi ((n Nat)) Nat) (lambda (n) (plus 1 n)))
```

The normal form of the body is `(add1 x3)`, where `x3` is the printer's
name for `n`. No trace of `plus` or `ind-Nat` remains.

```tartlet (after := tour) (output := "(the (Pi ((x3 Nat)) Nat) (lambda (x3) (ind-Nat x3 (lambda (x4) Nat) 1 (lambda (x4) (lambda (x5) (add1 x5))))))")
(the (Pi ((n Nat)) Nat) (lambda (n) (plus n 1)))
```

With the variable as first summand, the target of the induction is `x3`
and neither computation rule applies. The definition of `plus` has been
unfolded and its two applications have been reduced, but the `ind-Nat`
stays in the normal form. A computation blocked on a variable in this way is
called *neutral*.

The two functions return the same number for every numeral argument, and
their normal forms differ. Types are compared by their normal forms. A type
that mentions `(plus 1 n)` therefore agrees with one that mentions
`(add1 n)`, which is what the first session relied on when it proved that
equation with `same`. A type that mentions `(plus n 1)` does not agree with
it. The {ref "equality"}[section on equality] returns to this pair.

# Motives that depend on the target
%%%
tag := "dependent-motives"
%%%

Induction can compute a type. The following family assigns to each `n` the
type of tuples of `n` numbers.

```tartlet (after := tour) (name := tuple) (output := "(the U0 (Sigma ((x4 Nat)) (Sigma ((x5 Nat)) Trivial)))")
(define Tuple
  (the (Pi ((n Nat)) U0)
    (lambda (n)
      (ind-Nat n
        (lambda (k) U0)
        Trivial
        (lambda (k) (lambda (rest) (Sigma ((head Nat)) rest)))))))
(Tuple 2)
```

The motive `(lambda (k) U0)` says that every result is a type in `U0`. The
base is `Trivial`, the type whose single element is `sole`. The step puts
one more `Nat` in front of the tuple type for the predecessor.

With `Tuple` as its motive, an induction returns a value whose type depends
on the target.

```tartlet (after := tuple) (name := countdown) (output := "(the (Sigma ((x5 Nat)) (Sigma ((x6 Nat)) (Sigma ((x7 Nat)) Trivial))) (cons 2 (cons 1 (cons 0 sole))))")
(define countdown
  (the (Pi ((n Nat)) (Tuple n))
    (lambda (n)
      (ind-Nat n
        Tuple
        sole
        (lambda (k) (lambda (rest) (cons k rest)))))))
(countdown 3)
```

Rule Ind-Nat with $`M = \mathsf{Tuple}` asks for three things.

* The base checks against $`\mathsf{Tuple}(\mathsf{zero})`. By the first
  computation rule this type is `Trivial`, and `sole` checks against it.
* The step checks against
  $`\Pi(k:\mathsf{Nat}).\,\Pi(\mathit{ih}:\mathsf{Tuple}(k)).\,\mathsf{Tuple}(\mathsf{add1}(k))`.
  Here $`k` is a variable, so $`\mathsf{Tuple}(k)` is neutral. The target of
  $`\mathsf{Tuple}(\mathsf{add1}(k))` is a successor, and the second
  computation rule turns that type into
  $`\Sigma(\mathit{head}:\mathsf{Nat}).\,\mathsf{Tuple}(k)`. The pair
  `(cons k rest)` checks against it, because `k` is a `Nat` and `rest` has
  type $`\mathsf{Tuple}(k)`.
* The result has type $`\mathsf{Tuple}(n)`, which is the codomain that the
  annotation of `countdown` announces.

A step that returns `rest` unchanged offers a $`\mathsf{Tuple}(k)` where a
$`\mathsf{Tuple}(\mathsf{add1}(k))` is expected. The two normal forms
differ, and the definition is rejected.

```tartlet (after := tuple) (error := "types or values do not agree")
(define stuck
  (the (Pi ((n Nat)) (Tuple n))
    (lambda (n)
      (ind-Nat n
        Tuple
        sole
        (lambda (k) (lambda (rest) rest))))))
```

# The universe of a motive
%%%
tag := "motive-universe"
%%%

The judgment $`\Gamma \vdash M\;\mathsf{family}_i(A)` says that $`M` is a
function from $`A` to the types of the universe $`\mathcal{U}_i`. The rule
Ind-Nat uses it with $`A = \mathsf{Nat}`. The level $`i` is an output: the
checker finds it and the rule accepts any level. A lambda has no synthesis
rule, and a motive is usually written as a lambda without an annotation, so
the judgment has a rule of its own for that case.

$$`\frac{\Gamma, x:A \vdash B\;\mathsf{type}_i}{\Gamma \vdash \lambda x.\,B\;\mathsf{family}_i(A)} \quad (\mathrm{Family\text{-}Lam})`

The premise $`B\;\mathsf{type}_i` holds when $`B` synthesizes a type that
evaluates to $`\mathcal{U}_i`. Any other motive has to synthesize a function
type by the ordinary rules.

$$`\frac{\begin{gathered}M \text{ is not a lambda} \qquad \Gamma \vdash M \Rightarrow \Pi(x:D).\,C \\ \Gamma \vdash D \equiv A\;\mathsf{type} \qquad C[\widehat{x}/x] \Downarrow \mathcal{U}_i\end{gathered}}{\Gamma \vdash M\;\mathsf{family}_i(A)} \quad (\mathrm{Family\text{-}Synth})`

The domain $`D` of that function type has to be definitionally equal to
$`A`. In the last premise $`\widehat{x}` is a fresh variable of type $`A`,
and the codomain $`C` at that variable has to evaluate to a universe.

The motives of this section fall under these rules as follows.

* `(lambda (k) Nat)` is a lambda whose body `Nat` synthesizes `U0`, so
  $`i = 0`.
* `(lambda (k) U0)` is a lambda whose body `U0` synthesizes `U1`, so
  $`i = 1`. An induction that computes types needs no separate rule.
* `Tuple` is a name. It synthesizes $`\Pi(n:\mathsf{Nat}).\,\mathcal{U}_0`.
  The domain is `Nat` and the codomain evaluates to `U0`, so $`i = 0`.

The level is inferred once and is exact. In the next example the motive
`(lambda (k) U1)` has level 2, and the base has to be an element of `U1`.

```tartlet (output := "(the U1 U0)")
(ind-Nat 2 (lambda (k) U1) U0 (lambda (k) (lambda (T) T)))
```

Universes are not cumulative. `Nat` is an element of `U0` and not of `U1`,
so it is rejected as a base for the same motive.

```tartlet (error := "types or values do not agree")
(ind-Nat 2 (lambda (k) U1) Nat (lambda (k) (lambda (T) T)))
```

A motive that synthesizes a function type over another domain is rejected
by the premise $`D \equiv A`.

```tartlet (error := "types or values do not agree")
(define M
  (the (Pi ((a Atom)) U0)
    (lambda (a) Nat)))
(ind-Nat 2 M zero (lambda (k) (lambda (ih) ih)))
```

The level of a motive is written neither in source nor in printed results.
The checker records it in the elaborated term.
