import VersoManual
import Tartlet.Semantics.Typing
import PiirakkaBook.Diagrams

open Verso.Genre Manual InlineLean
open Verso.Code.External
open Tartlet.Semantics

set_option verso.exampleProject ".."
set_option verso.exampleModule "Tartlet.Semantics.Typing"

#doc (Manual) "Rules as relations" =>
%%%
tag := "relations"
%%%

On paper, the semantics of Tartlet is a collection of judgments, and each
judgment is defined by rules. A judgment holds when a derivation can be
built from its rules, and in no other case. Lean has a construction that
says exactly this, the inductive definition. The formalization uses it
throughout. Each judgment of the first chapter is an inductive relation,
and each rule is one of its constructors.

The result is close to a transcription. The definitions in
`Tartlet/Semantics` are not programs. They say which evaluations, which
normal forms, and which typings are correct, and nothing in them can be
run. This keeps them short, and it allows them to be compared with the
rules of the first chapter one at a time.

That comparison is the reason for this chapter. The theorems of the later
chapters are statements about these definitions. A proof that the checker
is sound is worth as much as the definition of the judgment that it is
sound for. So these definitions are the part of the development that has to
be read and believed, and the proofs are the part that Lean checks.

This section explains how an inductive definition works and how to read
one as a set of rules. It then shows the pattern on the two smallest rules
of the language.

# Inductive definitions

An inductive definition introduces a type by listing its constructors. The
plainest use is a type of data.

```lean
inductive Tree where
  | leaf : Tree
  | node (left right : Tree) : Tree
```

The values of `Tree` are the terms that can be built from the two
constructors, such as `Tree.node Tree.leaf Tree.leaf`, and there are no
others. The syntax and the values of Tartlet are data types of this kind.

The same construction defines a predicate. The declared type then takes
arguments and ends in `Prop`, the type of propositions.

```lean
inductive IsEven : Nat → Prop where
  | zero : IsEven 0
  | step (smaller : IsEven n) : IsEven (n + 2)
```

`IsEven` is a family of propositions, one for each number: `IsEven 0`,
`IsEven 1`, and so on. The constructors say how such a proposition is
proved. Read as rules, they are the following.

$$`\frac{}{\mathsf{IsEven}(0)} \quad (\mathrm{zero}) \qquad\qquad \frac{\mathsf{IsEven}(n)}{\mathsf{IsEven}(n + 2)} \quad (\mathrm{step})`

A constructor is turned into a rule in three steps.

* The type after the last colon is the conclusion.
* Each argument whose type is a proposition is a premise. `zero` has none.
  `step` has one, named `smaller`.
* A name that is not introduced anywhere, here `n`, is a variable of the
  rule. Lean adds it as an implicit argument, so the rule holds for every
  `n`.

A constructor is also a function. Given proofs of the premises, it returns
a proof of the conclusion. A proof built from constructors is therefore a
derivation.

```lean
example : IsEven 4 := IsEven.step (IsEven.step IsEven.zero)
```

Lean accepts an `example` when the term after `:=` has the type before it.
Here the term applies the rule `step` twice to the rule `zero`.

The word `inductive` says that the constructors are the only way to prove
the predicate. `IsEven k` holds exactly when a derivation exists. This
makes it possible to prove that it does not hold, by going through the
constructors and finding that none fits.

```lean
example : ¬ IsEven 1 := by
  intro derivation
  cases derivation
```

The tactic `cases` considers each constructor in turn. The conclusion of
`zero` is about `0`, and the conclusion of `step` is about a number of the
form `n + 2`. Neither can be `1`, so no case remains.

# A rule and its constructor

The judgments of Tartlet are defined in the same way. The
{ref "naturals"}[rules for the constructors of `Nat`] were these.

$$`\frac{}{\Gamma \vdash \mathsf{zero} \Leftarrow \mathsf{Nat}} \quad (\mathrm{Zero}) \qquad\qquad \frac{\Gamma \vdash n \Leftarrow \mathsf{Nat}}{\Gamma \vdash \mathsf{add1}(n) \Leftarrow \mathsf{Nat}} \quad (\mathrm{Add1})`

In Lean the checking judgment is the relation `Checks`. Its declaration
begins as follows.

```anchor Checks
  inductive Checks : {n : Nat} →
      SemanticContext n → Expr n → Value n → Term n → Prop where
```

`Checks` takes a context, an expression, a type, and a term, and the result
is a `Prop`. So `Checks context e A t` is a proposition. It reads: in
`context`, the expression `e` checks against the type `A`, and `t` is its
elaborated form. The first three arguments are the three parts of
$`\Gamma \vdash e \Leftarrow A`. The fourth has no counterpart on paper,
and the {ref "typing"}[section on typing] explains it. The argument `n` in braces is
implicit. It is the number of names in scope, and Lean fills it in.

The two rules are two of the constructors of `Checks`.

```anchor Checks.zero
    | zero : Checks context .zero .nat .zero
```

```anchor Checks.add1
    | add1
        (predecessorChecks : Checks context predecessor .nat predecessorTerm) :
        Checks context (.add1 predecessor) .nat (.add1 predecessorTerm)
```

They are read like the constructors of `IsEven`. `zero` has no premise.
`add1` has the premise `predecessorChecks`. The names `context`,
`predecessor`, and `predecessorTerm` are the variables of the rules, and
they play the part of $`\Gamma` and $`n` on paper.

An expression such as `.zero` or `.add1 predecessor` is a constructor
written without the name of its type. Lean finds the type from the position.
In the conclusion of `add1`, the first `.add1` builds an expression, `.nat`
is the value of the type `Nat`, and the second `.add1` builds a term.

# Derivations are terms

A derivation on paper and a proof in Lean have the same shape.

$$`\dfrac{\dfrac{\dfrac{}{\Gamma \vdash \mathsf{zero} \Leftarrow \mathsf{Nat}}}{\Gamma \vdash \mathsf{add1}(\mathsf{zero}) \Leftarrow \mathsf{Nat}}}{\Gamma \vdash \mathsf{add1}(\mathsf{add1}(\mathsf{zero})) \Leftarrow \mathsf{Nat}}`

```lean
example (context : SemanticContext n) :
    Checks context
      (.add1 (.add1 .zero)) .nat (.add1 (.add1 .zero)) :=
  Checks.add1 (Checks.add1 Checks.zero)
```

The term applies rule Add1 twice to rule Zero.

A judgment is refuted as `IsEven 1` was.

```lean
example (context : SemanticContext n) (term : Term n) :
    ¬ Checks context .zero .atom term := by
  intro derivation
  cases derivation with
  | conv synthesis _ => cases synthesis
```

This proves that `zero` does not check against `Atom`. The constructor
`zero` requires the type `.nat` and is discarded at once. One other
constructor could end in this conclusion. It is `conv`, the constructor for
rule Conv, and it needs a proof that `zero` synthesizes a type. A second
`cases` finds that no synthesis rule applies to `zero`.

The first chapter said that rule Conv is a fallback, used only when no
checking rule for the form applies. The Lean definition needs no such
priority. An expression with a checking rule of its own has no synthesis
rule, so `conv` and the other constructors never apply to the same
expression.

What `cases` does for one derivation, induction does for all of them. A
proof by induction on a derivation has one case for each constructor, and
may assume the claim for the premises. Most proofs of the later chapters
have this form.

# Relations and functions

A relation says which results are correct. It is not a procedure that
finds them. Nothing in the definition of `Checks` can be run, and nothing
in it promises that the question whether an expression checks can be
decided.

Some of the relations do follow the steps of a computation closely.
Read-back is the clearest case, and the {ref "read-back"}[section on
read-back] says why it belongs to the specification all the same.

There is a second reason for using relations, besides staying close to the
rules. A function in Lean has to terminate on every input, and it is far
from obvious that a type checker for Tartlet does. The checker evaluates
expressions, and evaluation runs the programs that the user wrote. A
relation can be written down without settling that question.

The functions that compute, and the theorems that connect them to the
relations of this chapter, are the subject of the next chapter.

# From paper to Lean

The rest of this chapter goes through the definitions in the order in
which they depend on each other. In each of them, the question is what had
to change when the rule on paper became a definition. A few answers come up
again and again.

* Names become numbers. A variable is an index into the scope, and the size
  of the scope is part of the type, as in `Expr n` above.
* Substitution disappears. Where a rule on paper substitutes an expression
  into a type, the Lean rule applies a stored function body to a value.
* A fresh variable becomes a move into a larger scope.
* Each typing judgment gains an output, the elaborated term.
* The context holds values and not expressions.

The Lean code in this chapter is quoted from the files in
`Tartlet/Semantics`, and the build of the book fails when a quotation no
longer matches its source.

# A map of the chapter

The following picture shows the relations of this chapter and how they
depend on each other. A box is a section. An arrow from one box to another
says that a definition in the first mentions a definition in the second.

```diagram
PiirakkaBook.Diagrams.relationMap
```

Each numbered arrow has a reason, and the reasons are what makes a type
checker for dependent types different from one for simple types.

1. Typing needs conversion. Rule Conv asks whether two types are equal,
   and rule Same asks it of the two sides of an equation.
2. Typing needs evaluation, because a type can depend on a value. Rule App
   evaluates the argument and computes the result type from its value.
3. Typing needs fresh variables. Rule Lam checks the body of a function
   with a variable in the place of the argument.
4. Read-back needs evaluation. To find the normal form of a function, it
   has to apply the function.
5. Read-back needs fresh variables, because it applies the function to a
   variable.
6. A context is well formed when each of its entries is typed.

The brace on the left says that running a program uses all three layers.
An expression is typed, evaluated, and read back.

The build of the book compares the arrows with the Lean code, and it
fails when an arrow is drawn for a dependency that the code does not
have. Two dependencies are left out to keep the picture readable: the
definitions of section 2.8 also mention evaluation and weakening.
