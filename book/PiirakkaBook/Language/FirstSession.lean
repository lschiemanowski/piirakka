import PiirakkaBook.Examples

open Verso.Genre Manual
open PiirakkaBook

#doc (Manual) "A first session" =>
%%%
tag := "first-session"
%%%

This section is a tour. By the end of it you will be able to read the
examples in the rest of the chapter. We state no rules here. The later
sections come back to each construct and give its rules.

To follow along, run `lake exe tartlet` in the repository. This starts the
interpreter. You submit a sequence of forms, each of which is a definition
or an expression. The interpreter checks every form, and for each expression
it prints the result of computing it. A submission is accepted or rejected
as a whole. If one form is rejected, nothing is printed and no definition
from the submission is kept. The examples in this book show a submission
followed by what the interpreter printed.

# Numbers

The natural numbers are built from `zero` and `add1`. A decimal numeral is
shorthand for the corresponding chain of constructors.

```tartlet (output := "2\n3")
2
(the Nat (add1 2))
```

The form `(the A e)` states that the expression `e` has the type `A`, and
the checker verifies the statement. The second expression needs it.

```tartlet (error := "this expression needs a type annotation")
(add1 2)
```

Tartlet does not guess the type of a constructor. Some expressions determine
their own type, among them variables, applications, and expressions of the
form `(the A e)`. Constructors such as `zero`, `add1`, and `lambda` do not.
They have to appear where the type is already known, and at the top level
nothing is known. A numeral is an exception, because the reader expands `2`
to `(the Nat (add1 (add1 zero)))`.

# Functions and definitions

A definition gives a name to an expression. Since the expression has to
determine its type, a defined function is normally written with `the`.

```tartlet (name := tour) (output := "5")
(define add-two
  (the (Pi ((n Nat)) Nat)
    (lambda (n) (add1 (add1 n)))))
(add-two 3)
```

The type `(Pi ((n Nat)) Nat)` is the type of functions that take a `Nat`
named `n` and return a `Nat`. The name is there because the result type of
a function may mention the argument. This one does not, and there is no
shorter notation for that case. A `lambda` binds one parameter, and
`(f a)` applies `f` to `a`.

Later submissions can use the definition. Asking for the function itself
shows the general shape of a result.

```tartlet (after := tour) (output := "(the (Pi ((x1 Nat)) Nat) (lambda (x1) (add1 (add1 x1))))")
add-two
```

Every result has the form `(the A v)`, where `v` is the value computed as
far as possible and `A` is its type, computed in the same way. Such a fully
computed expression is called a *normal form*. For a number the printer
writes the numeral alone. The printer chooses its own names for bound
variables, here `x1` for `n`.

# Induction in place of recursion

A definition cannot refer to itself.

```tartlet (error := "unknown name 'loop'")
(define loop
  (the (Pi ((n Nat)) Nat)
    (lambda (n) (loop n))))
```

A function that works its way down a number uses `ind-Nat`.

```tartlet (after := tour) (name := tour) (output := "6")
(define double
  (the (Pi ((n Nat)) Nat)
    (lambda (n)
      (ind-Nat n
        (lambda (k) Nat)
        zero
        (lambda (k) (lambda (twice) (add-two twice)))))))
(double 3)
```

The four operands of `ind-Nat` are, in order:

* the number to take apart, here `n`;
* the type of the result, here `Nat`;
* the result for `zero`, here `zero`;
* a function that takes a number `k` and the result for `k`, and returns
  the result for `(add1 k)`. Here it adds two to the result for `k`.

The second operand is written as a function because the result type may
depend on the number. Until the {ref "naturals"}[section on natural numbers]
it is always `(lambda (k) Nat)`.

A function of two arguments takes them one at a time. Its type has two
nested `Pi`s and its body has two nested `lambda`s. An application may list
several arguments: `(plus 2 3)` means `((plus 2) 3)`.

```tartlet (after := tour) (name := tour) (output := "5")
(define plus
  (the (Pi ((a Nat)) (Pi ((b Nat)) Nat))
    (lambda (a)
      (lambda (b)
        (ind-Nat a
          (lambda (k) Nat)
          b
          (lambda (k) (lambda (sum) (add1 sum))))))))
(plus 2 3)
```

This addition takes apart its first argument. The result for `zero` is `b`,
and the result for `(add1 k)` is one more than the result for `k`.

# Types that compute

Types are expressions, and they can contain function calls. The type
`(= Nat a b)` says that the numbers `a` and `b` are equal. Its only
constructor is `same`.

```tartlet (after := tour) (output := "(the (= Nat 4 4) same)")
(the (= Nat (plus 2 2) (double 2)) same)
```

To check `same`, the checker computes both sides of the equation and
compares the normal forms. Both are `4`, as the printed type shows. When
the normal forms differ, `same` is not an element of the type and the
submission is rejected.

```tartlet (after := tour) (error := "types or values do not agree")
(the (= Nat (plus 2 2) 5) same)
```

Here the result type of a function uses the name of the argument:

```tartlet (after := tour) (output := "(the (Pi ((x3 Nat)) (= Nat (add1 x3) (add1 x3))) (lambda (x3) same))")
(the (Pi ((n Nat)) (= Nat (plus 1 n) (add1 n)))
  (lambda (n) same))
```

The type says that `(plus 1 n)` equals `(add1 n)` for every `n`. A function
of this type returns, for each `n`, an element of the equation at that `n`.
The checker accepts `same` in the body because `(plus 1 n)` computes to
`(add1 n)` although `n` is unknown. A type whose meaning depends on a value
in this way is a *dependent type*, and most of this chapter is about the
rules that make such types work.

# Differences from Pie
%%%
tag := "differences-from-pie"
%%%

Tartlet is close to Pie, the language of _The Little Typer_. If you know
Pie, these are the differences you will notice.

* A definition has no separate `claim`. The type is given with `the`.
* `Pi`, `Sigma`, and `lambda` bind one parameter each. There are no
  abbreviations `->` and `Pair` for the non-dependent cases.
* Constructors never determine their own type. In Pie, `zero` and
  `(add1 n)` do.
* `ind-Nat` is the only eliminator for `Nat`. There is no `which-Nat`,
  `iter-Nat`, or `rec-Nat`.
* `same` takes no argument, and `replace` is the only eliminator for
  equality.
* There are no lists, vectors, or sum types.
* There is a universe for each level: `U0`, `U1`, and so on. Each is an
  element of the next, and `U` abbreviates `U0`. In Pie, `U` has no type.
* There is no `TODO`.
