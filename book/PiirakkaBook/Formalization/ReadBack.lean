import PiirakkaBook.Examples
import PiirakkaBook.Formalization.Evaluation
import PiirakkaBook.Formalization.Scopes
import Tartlet.Semantics.Conversion
import Tartlet.Proofs.Conversion

open Verso.Genre Manual InlineLean
open Verso.Code.External
open PiirakkaBook
open Tartlet.Semantics

set_option verso.exampleProject ".."
set_option verso.exampleModule "Tartlet.Semantics.ReadBack"

#doc (Manual) "Read-back and conversion" =>
%%%
tag := "read-back"
%%%

Read-back turns a value into a term in normal form. It may be a surprise
to find it in this chapter. The chapter is about what the language means,
and read-back looks like a part of the program that computes.

The reason is the way in which Tartlet defines definitional equality. Two
rules of the language need to know when two things are equal. Rule Conv
asks whether two types are equal, and rule Same asks it of the two sides
of an equation. There are two ways to say what that means.

* Declaratively. Equality is an inductive relation of its own, with rules
  for computation, for the $`\eta` rules, for equal parts of a larger
  expression, and for reflexivity, symmetry, and transitivity.
  Normalization is then an algorithm, and a theorem says that the algorithm
  decides the relation.
* By normal forms. Two expressions are equal when their values read back
  to the same normal form, and equality has no other definition.

Tartlet takes the second way, and the first chapter
{ref "definitional-equality"}[presented it] in that form. The typing
relation therefore refers to read-back, and read-back has to be part of
the specification. It is needed a second time for what the interpreter
prints, which is a normal form.

The division of this chapter still holds. Read-back is given here as
relations, which say what the normal form of a value is. The function that
computes it comes in the next chapter. But the relations of this section
have the shape of the algorithm. They are directed by the type, and there
is one rule for each case.

This has a cost. The properties that one expects of an equality are not
rules here. That it is symmetric and transitive, and that it contains the
computation rules and the $`\eta` rules, has to be proved about read-back.

*In a future version of Piirakka, we aim to define definitional equality declaratively rather than by normalization by evaluation. Read-back will then belong to the algorithm, and a theorem will connect it to the equality.*

# Three relations

The first chapter wrote $`Q(A)` for the normal form of a type, $`R(A, v)`
for the normal form of a value $`v` at the type $`A`, and $`N(q)` for that
of a neutral value. Each of the three is a relation in Lean.

```anchor ReadsType
  inductive ReadsType : {n : Nat} → Value n → Term n → Prop where
```

```anchor ReadsTerm
  inductive ReadsTerm : {n : Nat} → Value n → Value n → Term n → Prop where
```

```anchor ReadsNeutral
  inductive ReadsNeutral : {n : Nat} → Neutral n → Term n → Prop where
```

:::table +header
*
  * On paper
  * In Lean
  * In words
*
  * $`Q(A) = t`
  * `ReadsType type term`
  * the type value `type` has the normal form `term`
*
  * $`R(A, v) = t`
  * `ReadsTerm type value term`
  * the value `value`, read at the type `type`, has the normal form `term`
*
  * $`N(q) = t`
  * `ReadsNeutral computation term`
  * the blocked computation `computation` is written as `term`
:::

In each relation the result is the last argument. Three things hold for
all of them.

* Everything is in one scope. The values are of type `Value n`, and the
  result is a `Term n`. A neutral variable in the value becomes a variable
  with the same index in the term.
* The result is a `Term` and not an `Expr`. A normal form keeps the levels
  that the checker stored in its eliminators.
* In `ReadsTerm type value term`, both `type` and `value` are values. The
  type is not syntax. It is the value of a type, as it comes out of
  evaluation.

# Numbers

```anchor ReadsTerm.zero
    | zero : ReadsTerm (n := n) .nat .zero .zero
```

```anchor ReadsTerm.add1
    | add1 (predecessorRead : ReadsTerm .nat predecessor predecessorTerm) :
        ReadsTerm .nat (.add1 predecessor) (.add1 predecessorTerm)
```

These are the lines $`R(\mathsf{Nat}, \mathsf{zero}) = \mathsf{zero}` and
$`R(\mathsf{Nat}, \mathsf{add1}(v)) = \mathsf{add1}(R(\mathsf{Nat}, v))`
of the first chapter. A constructor is read from its last line, as in the
{ref "evaluation"}[section on evaluation].

* The first argument of the conclusion is the type at which the rule
  reads. For both rules it is `.nat`.
* The second is the value that the rule is for, `.add1 predecessor` in
  the second rule.
* The third is the result, `.add1 predecessorTerm`. The premise says where
  `predecessorTerm` comes from.

In the conclusion of `add1`, the first `.add1` builds a value and the
second builds a term. The `(n := n)` in `zero` names the scope, which no
argument of that rule mentions.

The number `2` is read back as follows.

```lean
example :
    ReadsTerm (n := 0) .nat
      (.add1 (.add1 .zero)) (.add1 (.add1 .zero)) :=
  ReadsTerm.add1 (ReadsTerm.add1 ReadsTerm.zero)
```

The value and the term are written with the same letters. They are a
`Value 0` and a `Term 0`, and the derivation goes through the value from
the outside to the inside.

# Neutral values

A neutral value consists of a type and a blocked computation. At a type
such as `Nat` it is read back by writing out the computation.

```anchor ReadsTerm.neutral
    | neutral
        (plain : PlainNeutralType expected)
        (neutralRead : ReadsNeutral computation term) :
        ReadsTerm expected (.neutral stored computation) term
```

```anchor PlainNeutralType
def PlainNeutralType (type : Value n) : Prop :=
  match type with
  | .nat | .atom | .eq .. | .neutral .. => True
  | _ => False
```

The second premise hands the blocked computation to `ReadsNeutral`. The
first premise restricts the rule. It holds when the type `expected` is
`Nat`, `Atom`, an equation, or a type that is itself neutral. For these
types the proof of the premise is `trivial`. At any other type the premise
is `False`, and the rule cannot be used.

This is the last line of the definition of $`R` in the first chapter,
which applied "in all other cases". A relation has no order among its
rules, so the Lean rule names its cases.

The rule reads at the type `expected`. The type `stored` inside the
neutral value does not occur in a premise.

```anchor ReadsNeutral.var
    | var (index : Fin n) : ReadsNeutral (.var index) (.var index)
```

```anchor ReadsNeutral.app
    | app
        (functionRead : ReadsNeutral function functionTerm)
        (argumentRead : ReadsTerm argument.type argument.value argumentTerm) :
        ReadsNeutral (.app function argument) (.app functionTerm argumentTerm)
```

A neutral variable becomes the variable with the same index. A blocked
application becomes an application. Its function is neutral and is read
by `ReadsNeutral`. Its argument is an ordinary value, and reading it back
needs a type. That type is `argument.type`, the one that
{ref "evaluation"}[evaluation] stored next to the argument when it built
the neutral value. This is what the stored types are for.

The section on evaluation computed the value of `(f zero)` for an unknown
function `f`. Reading it back gives the term that the evaluation started
from.

:::table +header
*
  * In Tartlet
  * In Lean
*
  * the value of `(f zero)`
  * `.neutral .nat (.app (.var 0) ⟨.nat, .zero⟩)`
*
  * its normal form `(f zero)`
  * `.app (.var 0) .zero`
:::

```lean
example :
    ReadsTerm (n := 1) .nat
      (.neutral .nat (.app (.var 0) ⟨.nat, .zero⟩))
      (.app (.var 0) .zero) :=
  ReadsTerm.neutral trivial
    (ReadsNeutral.app (ReadsNeutral.var 0) ReadsTerm.zero)
```

The proof has one step for each layer of the value. `ReadsTerm.neutral`
is for the neutral value of type `Nat`, `ReadsNeutral.app` for the blocked
application, `ReadsNeutral.var 0` for `f`, and `ReadsTerm.zero` for the
argument, read at its stored type `Nat`.

The rules for the other blocked eliminators follow `app`. A blocked
`ind-Nat` is read back as an `ind-Nat` whose motive, base, and step are
read at their stored types, and whose level is the stored level.

# Functions

```anchor ReadsTerm.lam
    | lam
        (codomainAtFresh :
          AppliesClosure codomain.weaken domain.freshNeutral bodyType)
        (functionAtFresh :
          Applies function.weaken domain.freshNeutral bodyValue)
        (bodyRead : ReadsTerm bodyType bodyValue bodyTerm) :
        ReadsTerm (.pi domain codomain) function (.lam bodyTerm)
```

This is the line
$`R(\Pi(x:A).\,B,\; f) = \lambda x.\,R(B,\; f\,x)`. The conclusion says
that a value `function`, read at a function type, becomes a `lambda`. The
three premises find the body, and the first two have the form that the
{ref "scopes"}[previous section] explained.

:::table +header
*
  * Premise
  * On paper
  * What it gives
*
  * `codomainAtFresh`
  * $`B` at a fresh $`x`
  * `bodyType`, the type of the body
*
  * `functionAtFresh`
  * $`f\,x`
  * `bodyValue`, the value of the body
*
  * `bodyRead`
  * $`R(B,\; f\,x)`
  * `bodyTerm`, the normal form of the body
:::

The first two premises open the codomain and the function with the same
fresh variable. Their results are values in scope `n + 1`, and the third
premise reads back in that scope. So `bodyTerm` is a `Term (n + 1)`, and
`.lam bodyTerm` is a `Term n`. The scope that was opened for the fresh
variable is closed again by the `lambda`.

The previous section followed `(lambda (n) (lambda (y) n))` under its two
binders. Here is the rest of that example, the inner function first.

:::table +header
*
  * In Tartlet
  * In Lean
*
  * the type `(Pi ((y Nat)) Nat)`
  * `natToNat`, which is `.pi .nat (.syntax .empty .nat)`
*
  * the value of `(lambda (y) n)`
  * `constantN`, a closure that has saved `n`
*
  * its normal form `(lambda (y) n)`
  * `.lam (.var 1)`
:::

```lean
example : ReadsTerm natToNat constantN (.lam (.var 1)) :=
  ReadsTerm.lam
    (codomainAtFresh := Applies.beta Evaluates.nat)
    (functionAtFresh := Applies.beta (Evaluates.var 1))
    (bodyRead :=
      ReadsTerm.neutral trivial (ReadsNeutral.var 1))
```

The codomain at the fresh `y` is `Nat`. The function at the fresh `y` is
`n`, which was shown in the previous section. The third premise reads `n`
at `Nat`. It is a neutral variable with index `1`, and it becomes the
variable `.var 1`.

The whole function is read at the type `(Pi ((n Nat)) (Pi ((y Nat)) Nat))`,
and the derivation above is the third premise of a second use of `lam`.

```lean
def natToNatToNat : Value 0 :=
  .pi .nat (.syntax .empty (.pi .nat .nat))

example :
    ReadsTerm natToNatToNat constantFunction
      (.lam (.lam (.var 1))) :=
  ReadsTerm.lam
    (codomainAtFresh :=
      Applies.beta (Evaluates.pi _ Evaluates.nat))
    (functionAtFresh := Applies.beta (Evaluates.lam _))
    (bodyRead :=
      ReadsTerm.lam
        (codomainAtFresh := Applies.beta Evaluates.nat)
        (functionAtFresh := Applies.beta (Evaluates.var 1))
        (bodyRead :=
          ReadsTerm.neutral trivial (ReadsNeutral.var 1)))
```

The result `.lam (.lam (.var 1))` is the term that the interpreter prints
as `(lambda (x0) (lambda (x1) x0))`.

The rule `lam` does not ask what kind of value `function` is. In the
examples it was a closure. It can be a neutral value as well, and the
result is a `lambda` all the same. Take the unknown `f` of type
`(Pi ((y Nat)) Nat)` again.

```lean
def unknownF : Value 1 := .neutral natToNat (.var 0)

theorem unknownF_reads :
    ReadsTerm natToNat unknownF
      (.lam (.app (.var 1) (.var 0))) :=
  ReadsTerm.lam
    (codomainAtFresh := Applies.beta Evaluates.nat)
    (functionAtFresh :=
      Applies.neutral (Applies.beta Evaluates.nat))
    (bodyRead :=
      ReadsTerm.neutral trivial
        (ReadsNeutral.app
          (ReadsNeutral.var 1)
          (ReadsTerm.neutral trivial (ReadsNeutral.var 0))))
```

The normal form of `f` at a function type is `(lambda (y) (f y))`. Under
the new binder, `y` has index `0` and `f` has index `1`. The second
premise is the blocked application of the section on evaluation, and the
third reads it back as in the part on neutral values above. The statement
is a `theorem` with a name because it is used again below.

This is where the rule $`f \equiv \lambda x.\,f\,x` of the first chapter
comes from. No rule states it. A function and its expansion have the same
normal form, because every function is read back as a `lambda`.

# The type decides

In `ReadsTerm type value term` the type picks the rule. The following
table lists the constructors of `ReadsTerm` by the type at which they
read.

:::table +header
*
  * The type is
  * Constructor
  * The normal form is
*
  * `.nat`
  * `zero`, `add1`
  * a number
*
  * `.atom`
  * `quote`
  * a quoted symbol
*
  * an equation
  * `same`
  * `same`
*
  * a universe
  * `universe`
  * a type, read by `ReadsType`
*
  * `.pi …`
  * `lam`
  * a `lambda`, for every value
*
  * `.sigma …`
  * `pair`
  * a `cons`, for every value
*
  * `.trivial`
  * `sole`
  * `sole`, for every value
*
  * `.absurd`
  * `absurd`
  * a neutral term with the annotation `(the Absurd …)`
*
  * `Nat`, `Atom`, an equation, or a neutral type
  * `neutral`
  * a neutral term, for a neutral value
:::

The three rows that say "for every value" are the three $`\eta` rules.
The rule for `Trivial` is the shortest of them.

```anchor ReadsTerm.sole
    | sole (value : Value n) : ReadsTerm .trivial value .sole
```

Whatever `value` is, its normal form at `Trivial` is `sole`.

```tartlet (output := "(the (Pi ((x0 Trivial)) Trivial) (lambda (x0) sole))")
(the (Pi ((x Trivial)) Trivial) (lambda (x) x))
```

The body of this function is the variable `x`. Read at `Trivial`, it
becomes `sole`.

```lean
example :
    ReadsTerm (n := 1) .trivial
      (.neutral .trivial (.var 0)) .sole :=
  ReadsTerm.sole _
```

The rule `pair` works like `lam`. It takes the two projections of the
value with the relations `ProjectsFirst` and `ProjectsSecond`, reads them
back, and puts a `cons` around the results. For a neutral pair the
projections are blocked, and the normal form is
`(cons (car p) (cdr p))`.

# Types

A type is a value too, and it is read back when the expected type is a
universe.

```anchor ReadsTerm.universe
    | universe (level : Nat) (typeRead : ReadsType type term) :
        ReadsTerm (.universe level) type term
```

This is $`R(\mathcal{U}_i, A) = Q(A)`. In this rule the argument named
`type` is in the position of the value, and the type at which it is read
is the universe.

`ReadsType` has one constructor for each kind of type. `Nat`, `Atom`,
`Trivial`, `Absurd`, and the universes are read back as themselves. A
neutral type is handed to `ReadsNeutral`. An equation has its type read
by `ReadsType` and its two sides by `ReadsTerm`. The rule for `Pi` goes
under a binder.

```anchor ReadsType.pi
    | pi
        (domainRead : ReadsType domain domainTerm)
        (codomainAtFresh :
          AppliesClosure codomain.weaken domain.freshNeutral codomainType)
        (codomainRead : ReadsType codomainType codomainTerm) :
        ReadsType (.pi domain codomain) (.pi domainTerm codomainTerm)
```

The domain is read in the current scope. The codomain is a closure. It is
opened with a fresh variable, and the result is read in the larger scope.
The rule for `Sigma` is the same with `.sigma` in the place of `.pi`.

The type `(Pi ((A U0)) (Pi ((x A)) A))` goes under two binders.

:::table +header
*
  * In Tartlet
  * In Lean
*
  * the value of the type
  * `.pi (.universe 0) (.syntax .empty (.pi (.var 0) (.var 1)))`
*
  * its normal form
  * `.pi (.universe 0) (.pi (.var 0) (.var 1))`
:::

```lean
def identityType : Value 0 :=
  .pi (.universe 0)
    (.syntax .empty (.pi (.var 0) (.var 1)))

example :
    ReadsType identityType
      (.pi (.universe 0) (.pi (.var 0) (.var 1))) :=
  ReadsType.pi
    (domainRead := ReadsType.universe 0)
    (codomainAtFresh :=
      Applies.beta (Evaluates.pi _ (Evaluates.var 0)))
    (codomainRead :=
      ReadsType.pi
        (domainRead :=
          ReadsType.neutral (ReadsNeutral.var 0))
        (codomainAtFresh := Applies.beta (Evaluates.var 1))
        (codomainRead :=
          ReadsType.neutral (ReadsNeutral.var 1)))
```

The outer domain `U0` is read as itself. Opening the outer codomain with
a fresh `A` gives the value of `(Pi ((x A)) A)`. Its domain is the neutral
type `A`, which is the variable with index `0`. Opening its codomain with
a fresh `x` gives `A` again, now with index `1`.

The value was built by evaluating a term, and reading it back has
returned that term. The same term appeared in the
{ref "scoped-syntax"}[section on syntax] as the result of the frontend
for this type.

# Equal normal forms

Two normal forms are compared by the relation `NormalEq`.

```anchor NormalEq (module := Tartlet.Semantics.Conversion)
def NormalEq (left right : Term n) : Prop :=
  sameNormalStructure left.eraseLevels right.eraseLevels
```

`NormalEq` first erases the levels from both terms. The function
`sameNormalStructure` then goes through the two expressions form by form.
It asks for the same form with the same parts, down to the same indices
and the same symbols. No renaming of bound variables is involved, because
a term has no names.

There is one exception. Two expressions `(the Absurd t)` and
`(the Absurd u)` count as the same, whatever `t` and `u` are. Read-back
puts this annotation around every value of type `Absurd`, so any two
elements of `Absurd` are equal. In the following example they are two
different variables.

```lean
example :
    NormalEq (n := 2)
      (.the .absurd (.var 0)) (.the .absurd (.var 1)) :=
  trivial

example : ¬ NormalEq (n := 2) (.var 0) (.var 1) := by
  intro equal
  cases equal
```

Definitional equality is read-back followed by this comparison. There is
one definition for types and one for values at a type.

```anchor TypesAgree (module := Tartlet.Semantics.Conversion)
def TypesAgree (left right : Value n) : Prop :=
  ∃ leftTerm rightTerm,
    ReadsType left leftTerm ∧ ReadsType right rightTerm ∧
      NormalEq leftTerm rightTerm
```

```anchor ValuesAgree (module := Tartlet.Semantics.Conversion)
def ValuesAgree (type left right : Value n) : Prop :=
  ∃ leftTerm rightTerm,
    ReadsTerm type left leftTerm ∧ ReadsTerm type right rightTerm ∧
      NormalEq leftTerm rightTerm
```

These are definitions and not inductive relations. `TypesAgree left right`
says that there are two terms with three properties: the first is a normal
form of `left`, the second is a normal form of `right`, and the two are
equal as normal forms. `ValuesAgree` says the same for two values that are
read at one type. Both definitions are in the namespace `Conversion`.

The typing rules use them where the first chapter wrote $`\equiv`. The
constructor `conv` of `Checks` has a premise `TypesAgree actual expected`,
and the constructor `same` has a premise
`ValuesAgree carrier left right` for the two sides of the equation.

The following definition is accepted because of such a premise.

```tartlet (output := "")
(define eta
  (the (Pi ((f (Pi ((y Nat)) Nat)))
         (= (Pi ((y Nat)) Nat) f (lambda (y) (f y))))
    (lambda (f) same)))
```

To check `same`, the two sides `f` and `(lambda (y) (f y))` have to agree
at the type `(Pi ((y Nat)) Nat)`, in the scope with `f`.

:::table +header
*
  * In Tartlet
  * In Lean
*
  * the value of `f`
  * `unknownF`, a neutral variable
*
  * the value of `(lambda (y) (f y))`
  * `expandedF`, a closure that has saved `f`
*
  * the normal form of both
  * `.lam (.app (.var 1) (.var 0))`
:::

```lean
def expandedF : Value 1 :=
  .lam (.syntax (.extend .empty unknownF)
    (.app (.var 1) (.var 0)))

theorem expandedF_reads :
    ReadsTerm natToNat expandedF
      (.lam (.app (.var 1) (.var 0))) :=
  ReadsTerm.lam
    (codomainAtFresh := Applies.beta Evaluates.nat)
    (functionAtFresh :=
      Applies.beta
        (Evaluates.app (Evaluates.var 1) (Evaluates.var 0)
          (Applies.neutral (Applies.beta Evaluates.nat))))
    (bodyRead :=
      ReadsTerm.neutral trivial
        (ReadsNeutral.app
          (ReadsNeutral.var 1)
          (ReadsTerm.neutral trivial (ReadsNeutral.var 0))))
```

The two values are of different kinds, a neutral variable and a closure.
Their read-backs are the same term. The proof of agreement gives the two
read-backs and the fact that a term is equal to itself as a normal form.

```lean
example :
    Conversion.ValuesAgree natToNat unknownF expandedF :=
  ⟨_, _, unknownF_reads, expandedF_reads, NormalEq.refl _⟩
```

The angle brackets supply the parts of the statement in order: the two
terms, which Lean finds from the proofs, then the three properties.

Two values that do not agree are refuted by going through the rules. The
numbers `0` and `1` have one read-back each at `Nat`, and the two normal
forms are different.

```lean
example :
    ¬ Conversion.ValuesAgree (n := 0)
      .nat .zero (.add1 .zero) := by
  intro ⟨_, _, leftRead, rightRead, equal⟩
  cases leftRead
  cases rightRead
  exact equal
```

This is the situation in which the interpreter reports that types or
values do not agree.

The opening of this section said that the properties of an equality have
to be proved for this definition. `NormalEq.refl` in the proof above is
one of these theorems. `NormalEq.symm`, `NormalEq.trans`, and
`Conversion.TypesAgree.trans` are others, and they are found in
`Tartlet/Proofs/Conversion.lean`.
