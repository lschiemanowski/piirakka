import PiirakkaBook.Examples
import Tartlet.Implementation.Check

open Verso.Genre Manual InlineLean
open PiirakkaBook
open Tartlet.Implementation

#doc (Manual) "Checking and normalization" =>

When an expression synthesizes a type, the checker can use that type to drive
other checks. For instance, an application first synthesizes the function's
type and checks the argument against its domain. It evaluates the argument
and applies the codomain closure to that value to obtain the result type.
When checking a synthesizing expression against an expected type, the fallback
compares the synthesized and expected types by conversion.

Tartlet universes are object-language types. `Nat` synthesizes `U0`, and
`Ui` synthesizes the next universe. Conversion compares universe levels
exactly, so an annotation with `U1` fails where the synthesized type is `U0`.

```tartlet (error := "types or values do not agree")
(the U1 Nat)
```

# Evaluation and read-back

The checker computes with semantic values, including values that represent
types. A lambda evaluates to a closure. An application whose function is an
unknown variable becomes a *neutral*, a value that records the operation
blocked on that variable. Read-back uses the type to turn values into syntax.
For example, at a function type it applies the function to a fresh neutral and
reads the result back as a lambda body. At a pair type it reads back the
projections at their respective types.

The normalizer synthesizes a type, evaluates the elaborated term, and reads
back both the type and the value. Conversion uses the same machinery to
compare types or to compare two values at a common type.

```lean
#check normalize
#check compareTypes
#check compareValues
```

# Division by two

The induction in `examples/division-by-two.tartlet` carries results for two
consecutive inputs. The following version runs the same recurrence on
quotients. Its induction hypothesis is a pair containing the answers for
`k` and `k + 1`. The step keeps the second answer and adds one to the first
to obtain the answer for `k + 2`.

```tartlet (output := "3\n3")
(define NatPair (Sigma ((at-n Nat)) Nat))
(define half
  (the (Pi ((n Nat)) Nat)
    (lambda (n)
      (car
        (ind-Nat n (lambda (k) NatPair)
          (cons zero zero)
          (lambda (k)
            (lambda (answers)
              (cons (cdr answers) (add1 (car answers))))))))))
(half 6)
(half 7)
```

The full program's motive depends on the input. Each `DivisionByTwo n`
contains a quotient $`q`, a remainder $`r`, a witness of $`r < 2`, and
evidence of $`n = 2q + r`. Its induction pair has types `DivisionByTwo k`
and `DivisionByTwo (add1 k)`. The step must build a result at
`DivisionByTwo (add-two k)`. It reuses the remainder and its bound,
increments the quotient, and uses `replace` to transport the equality
through two successors. Choosing addition that recurses on its first
argument lets conversion compute the two successors on the arithmetic side
of the equation.
