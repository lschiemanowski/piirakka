import PiirakkaBook.Examples
import PiirakkaBook.Formalization.Programs
import Tartlet.Proofs.ContextCorrectness
import Tartlet.Proofs.Correctness

open Verso.Genre Manual InlineLean
open Verso.Code.External
open PiirakkaBook
open Tartlet.Semantics Tartlet.Implementation Tartlet.Proofs

set_option verso.exampleProject ".."
set_option verso.exampleModule "Tartlet.Proofs.Statements"

#doc (Manual) "Normalization" =>
%%%
tag := "normalization"
%%%

When you enter an expression, the interpreter prints its normal form.
The examples of the first chapter relied on that. In this section we
ask what is known about the line that is printed. Is there always one?
Is it an expression of the language? What happens when it is entered
again?

The answers are the four parts of one structure.

```anchor NormalizationCorrect
structure NormalizationCorrect : Prop where
```

The theorem `normalizationCorrect` proves it. We go through the parts in
turn, and the following table says in advance what each one is about.

:::table +header
*
  * Part
  * In words
*
  * `specification`
  * the function `normalize` returns what the rules of the second chapter
    describe
*
  * `total`
  * every expression that has a type has a normal form
*
  * `rechecks`
  * the normal form is an expression of the same type
*
  * `roundTrip`
  * the normal form of a normal form is that normal form
:::

We follow one example through the section. The function `double` from
the {ref "evaluation"}[section on evaluation] doubles a number.

```tartlet (name := normalizationDouble) (output := "4\n(the (Pi ((x1 Nat)) Nat) (lambda (x1) (add1 (add1 (ind-Nat x1 (lambda (x2) Nat) 0 (lambda (x2) (lambda (x3) (add1 (add1 x3)))))))))")
(define double
  (the (Pi ((n Nat)) Nat)
    (lambda (n)
      (ind-Nat n
        (lambda (k) Nat)
        0
        (lambda (k) (lambda (r) (add1 (add1 r))))))))
(double 2)
(the (Pi ((n Nat)) Nat)
  (lambda (n) (double (add1 n))))
```

The first output is a number. The second is the normal form of a
function, and it differs from what was entered in three ways.

* The name `double` is gone. Its definition has been put in its place.
* One step of the induction has been computed. The target was
  `(add1 n)`, and so the two `add1` of the step are on the outside.
* The rest is an `ind-Nat` on the variable, which cannot be computed
  further. The printer has chosen the names `x1`, `x2`, and `x3`.

This line comes from four steps, which the
{ref "interpreter"}[function `normalize`] performs one after the other.
It synthesizes a type for the expression, evaluates the term that the
checker produced, reads the type back, and reads the value back at that
type. The output is the second read-back with the first as its
annotation. The relation for this is `NormalizesExpr` from the
{ref "programs"}[section on programs].

The first part of the structure connects the function with this
relation.

```anchor NormalizationCorrect.specification
  specification :
    ∀ {n} {context : SemanticContext n} {expression output},
    (normalize context expression).Returns output ↔
      NormalizesExpr context expression output
```

This is soundness and completeness for the normalizer, and the
{ref "soundness"}[section on these two] has shown it already. The
function returns an output exactly when the relation holds for that
output.

It is repeated here because it lets the other three parts be read in two
ways. They are stated with the function `normalize`. By this part, each
of them is also a statement about the relation, and so about the language
as the second chapter defines it.

# Every expression with a type has a normal form

```anchor NormalizationCorrect.total
  total : NormalizationTotal
```

This part refers to a definition of its own.

```anchor NormalizationTotal
def NormalizationTotal : Prop :=
  ∀ {n} {context : SemanticContext n} {expression term type},
    context.WellFormed → Synthesizes context expression term type →
    ∃ output, (normalize context expression).Returns output
```

There are two assumptions and a conclusion.

* The context is well formed, as in the
  {ref "termination"}[section on termination].
* The expression synthesizes a type. This is a derivation of the
  relation `Synthesizes`, with some term and some type.
* Then there is an output that `normalize` returns.

The conclusion says `Returns`. The previous section showed that the
normalizer finishes on every expression in a well-formed context, with a
value or with a rejection. For an expression that has a type, this part excludes the
rejection.

Three of the four steps could go wrong, as far as the definitions are
concerned. The evaluator does not finish on every term. The section on
computations showed that with the self-application, and the previous
section built a type that the checker could not open. Read-back
evaluates as well. To read the function of the example back, it applies
the function to a fresh variable, and this is where the step of the
induction was computed. This part of the theorem says that none of it
goes wrong for an expression that has a type. Its term has a value, and
the value and the type can be read back.

In type theory this property is called *normalization*. It is plausible
for Tartlet, which has no way of writing a function that calls itself.
The only recursion is `ind-Nat`, and it goes from a number to the number
before it. The proof is another matter, and the last chapter gives an
account of it.

Together with soundness, the statement can be put in terms of the
functions alone. What the checker accepts, the normalizer prints.

```lean
example {context : SemanticContext n}
    {expression : Expr n} {result : SynthResult n}
    (wellFormed : context.WellFormed)
    (accepted :
      (synth context expression).Returns result) :
    ∃ output,
      (normalize context expression).Returns output :=
  normalizationCorrect.total wellFormed
    (checkerSound.synthesis accepted)
```

A small case is the expression `x` in the context `afterX` of the second
chapter, in which `x` is defined as `0`. Rule Var gives it a type, and
so it has a normal form.

```lean
example :
    ∃ output,
      (normalize afterX (.var 0)).Returns output :=
  normalizationCorrect.total afterX_wellFormed
    (Synthesizes.var 0)
```

The theorem says that there is an output. Which one it is follows from
the first part and the derivation `x_normalizes` of the section on
programs.

```lean
theorem x_returned :
    (normalize afterX (.var 0)).Returns
      (.the .nat .zero) :=
  normalizationCorrect.specification.mpr x_normalizes
```

# The normal form can be entered again

The output of the example is a line of Tartlet. It can be given to the
interpreter as input.

```tartlet (after := normalizationDouble) (output := "(the (Pi ((x1 Nat)) Nat) (lambda (x1) (add1 (add1 (ind-Nat x1 (lambda (x2) Nat) 0 (lambda (x2) (lambda (x3) (add1 (add1 x3)))))))))")
(the (Pi ((x1 Nat)) Nat)
  (lambda (x1)
    (add1 (add1
      (ind-Nat x1
        (lambda (x2) Nat)
        0
        (lambda (x2) (lambda (x3) (add1 (add1 x3)))))))))
```

The interpreter accepts it and prints the same line. The last two parts
of the structure say that this is so for every output. The third part is
about the fact that the line is accepted.

```anchor NormalizationCorrect.rechecks
  rechecks :
    ∀ {n} {context : SemanticContext n} {expression term type output},
    context.WellFormed → Synthesizes context expression term type →
    (normalize context expression).Returns output →
    ∃ rechecked recheckedType,
      Synthesizes context output.eraseLevels rechecked recheckedType ∧
      Conversion.TypesAgree type recheckedType
```

The statement has three assumptions. The context is well formed, the
expression synthesizes the type `type`, and the normalizer returns
`output`. The conclusion is in the last three lines.

* `output.eraseLevels` is the output as an expression. The output is a
  `Term`, and the checker takes an `Expr`. The two differ in the universe
  levels that the checker stores in the eliminators, and `eraseLevels`
  removes them, as the {ref "scoped-syntax"}[section on syntax]
  described. The checker finds them anew.
* That expression synthesizes a type, `recheckedType`, with some term
  `rechecked`.
* The new type agrees with the type of the original expression.

:::table +header
*
  * In the statement
  * In the example
*
  * `expression`
  * `(the (Pi ((n Nat)) Nat) (lambda (n) (double (add1 n))))`
*
  * `type`
  * the value of `(Pi ((n Nat)) Nat)`
*
  * `output`
  * the line that was printed
*
  * `output.eraseLevels`
  * that line as input
*
  * `recheckedType`
  * the value of `(Pi ((x1 Nat)) Nat)`
:::

The last line of the statement says `TypesAgree`, and it does not say
that the two types are equal. Types are values here. Two values of the
same type can be different pieces of data, because a closure stores an
environment, and the environment depends on how the value came about.
`TypesAgree` is the definitional equality of the
{ref "read-back"}[section on read-back]: the two types have the same
normal form.

So a normal form is more than a picture of a value. It is an expression
of the language, it has a type by the rules, and that type is the type of
the expression that it came from.

For the expression `x` the output was `(the Nat zero)`, and the theorem
gives the following.

```lean
example :
    ∃ rechecked recheckedType,
      Synthesizes afterX (.the .nat .zero)
        rechecked recheckedType ∧
      Conversion.TypesAgree .nat recheckedType :=
  normalizationCorrect.rechecks afterX_wellFormed
    (Synthesizes.var 0) x_returned
```

One remark on the reach of this part. It is about terms and expressions
as Lean values. The interpreter also prints the term as text, with names
that it has chosen, and reads text when it is entered. These two steps
are not covered by the theorem. They belong to the frontend, which is
tested and not proved.

# Normalizing again changes nothing

The fourth part is about what the interpreter prints for the line that
was entered again.

```anchor NormalizationCorrect.roundTrip
  roundTrip :
    ∀ {n} {context : SemanticContext n} {expression output},
    context.WellFormed → (normalize context expression).Returns output →
    ∃ again,
      (normalize context output.eraseLevels).Returns again ∧
      NormalEq output again
```

If the normalizer returns `output` for an expression, then it also
returns something for `output.eraseLevels`. This is called `again`, and
it is equal to `output` as a normal form.

`NormalEq` is the comparison of normal forms from the section on
read-back. Two terms are equal in this sense when they are the same
after their levels have been erased. There is one exception, which is
that two annotations at `Absurd` always count as equal. It is the
comparison that the language itself uses for definitional equality, and
the theorem claims this equality and no stronger one.

There is no assumption about a type in this part. An expression for
which the normalizer returns has one, because synthesis is the first
step of the normalizer.

For `x`, the second normal form can be computed. It is the first one.

```lean
example :
    ∃ again,
      (normalize afterX (.the .nat .zero)).Returns
        again ∧
      NormalEq (.the .nat .zero) again :=
  normalizationCorrect.roundTrip afterX_wellFormed
    x_returned

example :
    (normalize afterX (.the .nat .zero)).Returns
      (.the .nat .zero) := by
  simp [normalize, synth, formType, check, eval,
    readType, readTerm, afterX]
```

This part is what the word _normal_ rests on. The development has no
definition of the shape of a normal form. It does not say, for example,
that a normal form contains no `lambda` that is applied to an argument.
What it proves is that a normal form is stable: the normalizer finds
nothing more to do with it.

# The value has the type of the expression

One more theorem belongs here, although it is not a part of the
structure. It is about the value of an expression, before the annotation
is put around it.

```lean
example {context : SemanticContext n}
    {expression : Expr n} {term : Term n}
    {type value : Value n}
    (wellFormed : context.WellFormed)
    (typed : Synthesizes context expression term type)
    (evaluated : Evaluates context.values term value) :
    ∃ normal elaborated,
      ReadsTerm type value normal ∧
      Checks context normal.eraseLevels type
        elaborated :=
  synthesisPreservation wellFormed typed evaluated
```

Take an expression of type `type` whose term evaluates to `value`. Then
the value can be read back at that type, as a term `normal`. Entered
again, `normal` checks against `type`.

This is the property that is usually called _preservation_: computing
does not take a term out of its type. It differs from the third part of
the structure in two points. The term is checked without its annotation,
and it is checked against the original type itself. For the example, it
says that the `lambda` of the output checks against the value of
`(Pi ((n Nat)) Nat)`.

# What the parts say together

For an expression that the checker accepts in a session, the four parts
give the following.

* The interpreter prints a normal form, by `total`.
* It is the normal form that the rules describe, by `specification`.
* It is an expression of the same type, by `rechecks`.
* Entered again, it gives itself, by `roundTrip`.

These are the answers to the three questions from the beginning. There
is an output for every expression that has a type, and for every other
expression there is a rejection. The output is an expression of the
language. Entered again, it is printed again.

Normalization has a further use. If an expression had the type `Absurd`,
it would have a normal form, like every expression with a type. It turns
out that there is nothing that this normal form could be. The
{ref "consistency"}[next section] states the theorem that follows: no
expression of a session has the type `Absurd`.
