import PiirakkaBook.Examples
import Tartlet.Proofs.Correctness

open Verso.Genre Manual InlineLean
open PiirakkaBook
open Tartlet.Semantics Tartlet.Implementation

#doc (Manual) "Checking a successor" =>
%%%
tag := "checking-a-successor"
%%%

The expression `(add1 zero)` constructs the successor of zero. At the top
level Piirakka needs to synthesize a type for the submitted expression. The
annotation `(the Nat ...)` supplies the type against which to check the body.

```tartlet (output := "1")
(the Nat (add1 zero))
```

Piirakka evaluates the checked term, reads back its value, and prints the
result as the numeral `1`. The unannotated constructor asks the checker to
synthesize a type directly.

```tartlet (error := "this expression needs a type annotation")
(add1 zero)
```

# The rule

Write $`\Gamma \vdash n \Leftarrow \mathsf{Nat}` for the judgment that
$`n` checks against `Nat` in context $`\Gamma`. The premise of the *Add1*
rule checks the predecessor in that same context.

$$`\frac{\Gamma \vdash n \Leftarrow \mathsf{Nat}}{\Gamma \vdash \mathsf{add1}(n) \Leftarrow \mathsf{Nat}} \quad (\mathrm{Add1})`

In Lean, `Checks` also records the elaborated term. In `Checks.add1`, the
premise supplies the elaboration of the predecessor. The conclusion wraps
that term in `add1`.

```lean
#check Checks.add1
```

# The checker

The checker receives a semantic value for the expected type. At `Nat`, it
recursively checks the predecessor and constructs the successor of the
elaborated term. At any other expected type it returns `unexpectedShape`.
This equation is checked against the implementation of `check`.

```lean
example (context : SemanticContext n) (pred : Expr n)
    (expected : Value n) :
    check context (.add1 pred) expected = (do
      match expected with
      | .nat => return .add1 (← check context pred .nat)
      | _ => throw .unexpectedShape) := by
  cases expected <;> rw [check] <;> simp
```

# The proof

Soundness starts from a successful return of `check`. In the successor case,
success requires the expected type to be `Nat` and the recursive call to
return the elaborated predecessor. The soundness proof uses its induction
hypothesis on that recursive return and applies `Checks.add1`. The same
step can be written using the public soundness theorem for the predecessor.

```lean
example {context : SemanticContext n} {pred : Expr n}
    {term : Term n}
    (returned : (check context pred .nat).Returns term) :
    Checks context (.add1 pred) .nat (.add1 term) := by
  have checked := check_sound returned
  exact Checks.add1 checked
```

Completeness starts from a derivation. In the `Checks.add1` case, its premise
gives the derivation for the predecessor. The induction hypothesis gives a
successful recursive call, and the checker wraps its result in `add1`. Both
directions refer to the same returned term.

```lean
example {context : SemanticContext n} {expression : Expr n}
    {expected : Value n} {term : Term n} :
    (check context expression expected).Returns term ↔
      Checks context expression expected term :=
  ⟨check_sound, check_complete⟩
```
