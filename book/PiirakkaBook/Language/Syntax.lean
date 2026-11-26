import PiirakkaBook.Examples

open Verso.Genre Manual
open PiirakkaBook

#doc (Manual) "Syntax and binding" =>
%%%
tag := "syntax"
%%%

The {ref "first-session"}[first session] used most of Tartlet's forms. This
section lists all of them and says how names work.

# Expressions

The following grammar defines the expressions of Tartlet, and with them
forms and programs.

```
t, A, B ::= x                        variable
          | Ui                       universe, for i = 0, 1, 2, ...
          | (the A t)                annotation
          | (Pi ((x A)) B)           function type
          | (lambda (x) t)           function
          | (t u)                    application
          | (Sigma ((x A)) B)        pair type
          | (cons t u)               pair
          | (car t) | (cdr t)        projections
          | Nat | zero | (add1 t)    natural numbers
          | (ind-Nat t M b s)        induction
          | (= A t u)                equality type
          | same                     its constructor
          | (replace p M b)          transport
          | Trivial | sole           unit type and its element
          | Absurd                   empty type
          | (ind-Absurd p A)         elimination of the empty type
          | Atom | (quote a)         atoms

form    ::= t | (define x t)
program ::= form ...
```

Read `::=` as _is one of_ and `|` as _or_. The first rule then says that an
expression is a variable, or a universe, or an annotation, and so on down
the list. The text on the right of each line describes the form and is not
part of the grammar.

Parentheses and words such as `the`, `Pi`, and `zero` are written exactly
as shown. The single letters are placeholders. `x` stands for a name, `a`
for a symbol, and `i` for a number, so that `Ui` covers `U0`, `U1`, and so
on. Every other letter stands for an expression, which is built by this
same grammar. The line `(Pi ((x A)) B)`, for example, describes
`(Pi ((n Nat)) Nat)`, with the name `n` for `x` and the expression `Nat`
for both `A` and `B`. Since any expression can fill such a placeholder,
expressions nest to any depth.

The grammar uses several letters for expressions to suggest the role they
play: `t` and `u` for an arbitrary expression, `A` and `B` for an
expression used as a type, `M` for a motive, `b` and `s` for a base and a
step, and `p` for a proof. This is a hint for the reader and nothing more.
There is one kind of expression, and types and their elements share this
syntax.

The last two rules say that a form is an expression or a definition, and
that a program is a sequence of any number of forms.

Every keyword takes exactly the operands shown. Each binder introduces one
name, and `define` occurs at the top level only.

# Abbreviations

The reader accepts some alternative spellings and expands them before
anything is checked.

:::table +header
*
  * Input
  * Meaning
*
  * `Π`, `Σ`, `λ`
  * `Pi`, `Sigma`, `lambda`
*
  * `U`
  * `U0`
*
  * `'a`
  * `(quote a)`
*
  * `(f a b)`
  * `((f a) b)`
*
  * a numeral such as `2`
  * `(the Nat (add1 (add1 zero)))`
:::

A semicolon starts a comment that runs to the end of the line.

```tartlet (output := "(the (Pi ((x0 Nat)) Nat) (lambda (x0) x0))\n(the U1 U0)\n(the Atom (quote pie))")
; the identity function on Nat
(the (Π ((n Nat)) Nat) (λ (n) n))
U
(the Atom 'pie)
```

The printer writes the long spellings and always shows the level of a
universe.

An application is the only form that takes a variable number of operands.
A `lambda` with two parameters is malformed. The message names the keyword
by its short spelling.

```tartlet (error := "malformed 'λ' expression")
(the (Pi ((n Nat)) (Pi ((m Nat)) Nat))
  (lambda (n m) n))
```

The keywords are reserved and cannot be used as names.

```tartlet (error := "'zero' is reserved")
(define zero 1)
```

# Names and scope

Four forms introduce a name.

* `(lambda (x) t)` binds `x` in the body `t`.
* `(Pi ((x A)) B)` and `(Sigma ((x A)) B)` bind `x` in `B`. The name is not
  in scope in `A`.
* `(define x t)` makes `x` available to all later forms. The name is not in
  scope in `t`, and it cannot be defined a second time.

Scope is lexical. A name refers to the nearest enclosing binder of that
name, and to a definition if no binder encloses it. An inner binder shadows
an outer one.

```tartlet (output := "(the (Pi ((x1 Nat)) (Pi ((x2 Nat)) Nat)) (lambda (x1) (lambda (x2) x2)))\n2")
(define second
  (the (Pi ((x Nat)) (Pi ((x Nat)) Nat))
    (lambda (x) (lambda (x) x))))
second
(second 1 2)
```

The innermost `x` refers to the second parameter. The printed result shows
this, because the printer gives every binder a different name.

The choice of a bound name does not affect the meaning of an expression.
The functions `(lambda (x) x)` and `(lambda (y) y)` are the same function,
and the checker accepts `same` as a proof of that.

```tartlet (output := "(the (= (Pi ((x0 Nat)) Nat) (lambda (x0) x0) (lambda (x0) x0)) same)")
(the (= (Pi ((x Nat)) Nat)
        (lambda (x) x)
        (lambda (y) y))
  same)
```

Computation respects scope as well. In the next example the argument `y` is
passed to a function whose body binds another `y`.

```tartlet (output := "(the (Pi ((x1 Nat)) (Pi ((x2 Nat)) Nat)) (lambda (x1) (lambda (x2) x1)))")
(define const
  (the (Pi ((x Nat)) (Pi ((y Nat)) Nat))
    (lambda (x) (lambda (y) x))))
(the (Pi ((y Nat)) (Pi ((z Nat)) Nat))
  (lambda (y) (const y)))
```

Replacing `x` by `y` in the text `(lambda (y) x)` would give
`(lambda (y) y)`, where the argument has been captured by the inner binder.
The result is `(lambda (x2) x1)`: the function still returns the outer
variable. The rules of this chapter write $`t[u/x]` for the substitution of
$`u` for $`x` in $`t`, and it always means this capture-avoiding
substitution.

A quoted symbol is not a name. The atom `'x` is unaffected by any binder of
`x`.
