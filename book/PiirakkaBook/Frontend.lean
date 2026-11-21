import PiirakkaBook.Examples

open Verso.Genre Manual InlineLean
open PiirakkaBook
open Tartlet.Frontend Tartlet.Semantics

#doc (Manual) "From source to scoped syntax" =>

`Session.submit` starts with the S-expression reader. Its result records an
input position on each atom and list. The resolver receives those forms and
the names already available in the session. It recognizes constructors, folds
multi-argument applications into nested applications, and turns each variable
name into a position in the current scope.

```lean
#check readSExprs
#check resolveProgram
#check Syntax.var
#check Syntax.lam
```

A `Syntax Level n` term has `n` slots available for free variables. A variable
uses an index of type `Fin n`, which rules out out-of-range indices. Index `0`
selects the newest binding. A lambda body has type `Syntax Level (n + 1)`.
For `Pi` and `Sigma`, the additional slot is available in the codomain, while
the domain uses the original scope.

```tartlet (output := "3\n7")
(define pick-outer
  (the (Pi ((x Nat)) (Pi ((y Nat)) Nat))
    (lambda (x) (lambda (y) x))))
(define pick-inner
  (the (Pi ((x Nat)) (Pi ((y Nat)) Nat))
    (lambda (x) (lambda (x) x))))
(pick-outer 3 7)
(pick-inner 3 7)
```

The final `x` in `pick-outer` resolves to slot `1`. In `pick-inner`, the
new `x` shadows the old one, so the occurrence resolves to slot `0`. Function
values carry closures that capture the lexical environment. Evaluation uses
that environment and places the argument in the new slot.

The resolver produces `Expr n`, which is `Syntax Unit n`. The checker
produces `Term n`, which is `Syntax Nat n`. The latter records the inferred
universe level of each eliminator. For example, in an `ind-Nat` application,
the checker obtains the level from the codomain universe of the motive.
Scope indices constrain both representations. Typing comes from the checker
and from the derivations that justify its results.
