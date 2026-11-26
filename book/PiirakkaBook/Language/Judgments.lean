import PiirakkaBook.Examples

open Verso.Genre Manual
open PiirakkaBook

#doc (Manual) "Judgments" =>
%%%
tag := "judgments"
%%%

The rules in the following sections are stated with a small number of
judgments. This section introduces them, together with the rules that do
not belong to a particular type.

# Notation

The rules use mathematical notation for expressions.

:::table +header
*
  * Notation
  * Syntax
*
  * $`\mathcal{U}_i`
  * `Ui`
*
  * $`\Pi(x:A).\,B`
  * `(Pi ((x A)) B)`
*
  * $`\Sigma(x:A).\,B`
  * `(Sigma ((x A)) B)`
*
  * $`\lambda x.\,t`
  * `(lambda (x) t)`
*
  * $`f\,u`
  * `(f u)`
*
  * $`(t:A)`
  * `(the A t)`
*
  * $`\langle a,d\rangle`
  * `(cons a d)`
*
  * $`a =_A b`
  * `(= A a b)`
:::

The remaining forms keep their names, with the operands in parentheses, as
in $`\mathsf{add1}(n)` and $`\mathsf{ind\text{-}Nat}(n;M;b;s)`.

# Contexts

A context $`\Gamma` lists the names in scope, oldest first. It has two
kinds of entry.

$$`x : A \qquad\qquad x : A := v`

The first is a variable of type $`A`. The body of a `lambda`, `Pi`, or
`Sigma` is checked in a context extended by such an entry. A variable has
no value. It stands for an arbitrary element of its type.

The second is a definition with type $`A` and value $`v`. For
`(define x t)` the interpreter determines the type $`A` of `t`, evaluates
`t` to a value $`v`, and adds the entry $`x : A := v` for the forms that
follow.

Computation replaces a defined name by its value, which is how `(plus 2 3)`
became `5` in the first session. A defined name therefore never appears in
a normal form.

```tartlet (output := "(the (Pi ((x1 Nat)) Nat) (lambda (x1) 3))")
(define two 2)
(the (Pi ((n Nat)) Nat) (lambda (n) (add1 two)))
```

# Synthesis and checking

There are two typing judgments.

* $`\Gamma \vdash t \Rightarrow A` says that $`t` *synthesizes* the type
  $`A`. The context and the expression are given, and the rules determine
  the type.
* $`\Gamma \vdash t \Leftarrow A` says that $`t` *checks* against the type
  $`A`. Here the type is given as well.

The first session said that some expressions determine their own type.
Those are the expressions with a synthesis rule.

:::table +header
*
  * Synthesize
  * Check only
*
  * names
  * `lambda`
*
  * `(the A t)`
  * `cons`
*
  * applications, `car`, `cdr`
  * `zero`, `add1`
*
  * `ind-Nat`, `replace`, `ind-Absurd`
  * `same`, `sole`
*
  * all types: `Ui`, `Nat`, `Pi`, `Sigma`, `=`, and the others
  * quoted atoms
:::

The right column holds the constructors. A constructor alone does not say
enough about its type. `(lambda (x) x)` is the identity function on every
type, `same` proves every equation whose sides agree, and `(cons 1 2)` is
an element of many pair types once the second type may depend on the first
component. With the type given there is nothing to guess. The price is
that definitions and top-level expressions, which have to synthesize, need
`the` around a constructor.

A name synthesizes the type that the context records for it.

$$`\frac{\operatorname{lookupType}(\Gamma,x) = A}{\Gamma \vdash x \Rightarrow A} \quad (\mathrm{Var})`

The lookup takes the nearest entry for $`x`, which can be a variable or a
definition.

An annotation turns a checking problem into an expression that synthesizes.

$$`\frac{\Gamma \vdash A\;\mathsf{type}_i \qquad \Gamma \vdash t \Leftarrow A}{\Gamma \vdash (t:A) \Rightarrow A} \quad (\mathrm{Ann})`

Its first premise requires the annotation to be a type. In Tartlet a type
is itself an element of a type. The types of types are the *universes*
`U0`, `U1`, and so on, written $`\mathcal{U}_i` in the rules. `Nat`, for
example, is an element of `U0`. The {ref "universes"}[next section]
introduces them properly. For now it is enough to know that every type
belongs to exactly one universe, and that the number $`i` of that universe
is called the level of the type.

The judgment $`\Gamma \vdash A\;\mathsf{type}_i` says that $`A` is a type in
the universe $`\mathcal{U}_i`. It has a single rule.

$$`\frac{\Gamma \vdash A \Rightarrow S \qquad S \Downarrow \mathcal{U}_i}{\Gamma \vdash A\;\mathsf{type}_i} \quad (\mathrm{Type})`

Here $`S \Downarrow \mathcal{U}_i` means that $`S` evaluates to the
universe $`\mathcal{U}_i`. So an expression is a type when it synthesizes a
universe, and the index $`i` is read off from that universe. It is found,
not chosen.

```tartlet (error := "unexpected type or value")
(the 3 4)
```

The annotation `3` synthesizes `Nat`, which is not a universe.

In the other direction, an expression that synthesizes can be checked.

$$`\frac{\Gamma \vdash t \Rightarrow A \qquad \Gamma \vdash A \equiv B\;\mathsf{type}}{\Gamma \vdash t \Leftarrow B} \quad (\mathrm{Conv})`

The second premise compares the synthesized type with the expected one.
Rule Conv is a fallback. It applies to an expression when no checking rule
for its form does, so the constructors never reach it.

The three rules already explain the first session's `(the Nat (add1 2))`.

* By rule Ann, `Nat` has to be a type, and `(add1 2)` has to check against
  `Nat`. The first holds because `Nat` synthesizes `U0`.
* By rule Add1 from the {ref "naturals"}[section on natural numbers], `2`
  has to check against `Nat`.
* The numeral `2` is the annotation `(the Nat (add1 (add1 zero)))`, and an
  annotation has no checking rule of its own. Rule Conv applies. The
  annotation synthesizes `Nat` by rule Ann, and `Nat` agrees with the
  expected type `Nat`.

# Types are computed

The premise $`A \equiv B\;\mathsf{type}` of rule Conv is *definitional
equality*. Two expressions are definitionally equal when computing both as
far as possible gives the same normal form. Computation replaces defined
names by their values, applies functions to arguments, and runs
eliminators on constructors. Each of the following sections adds its
computation rules, and the
{ref "definitional-equality"}[section on normalization] gives the complete
definition.

The checker computes a type before it looks at its shape. Rule Add1 asks
for the expected type `Nat`. A name defined as `Nat` serves equally well.

```tartlet (name := number) (output := "3")
(define Number Nat)
(the Number (add1 2))
```

Rule Conv unfolds definitions in the same way. Below, `three` synthesizes
the type `Number`, and the annotation expects `Nat`.

```tartlet (after := number) (output := "3")
(define three (the Number 3))
(the Nat three)
```

The comparison is exact. No rule converts an element of one type into an
element of another, and when the normal forms differ the expression is
rejected.

```tartlet (after := number) (error := "types or values do not agree")
(define three (the Number 3))
(the Atom three)
```

# The judgments of this chapter

:::table +header
*
  * Judgment
  * Meaning
*
  * $`\Gamma \vdash t \Rightarrow A`
  * $`t` synthesizes the type $`A`
*
  * $`\Gamma \vdash t \Leftarrow A`
  * $`t` checks against the type $`A`
*
  * $`\Gamma \vdash A\;\mathsf{type}_i`
  * $`A` synthesizes a type that evaluates to $`\mathcal{U}_i`
*
  * $`\Gamma \vdash M\;\mathsf{family}_i(A)`
  * $`M` is a family of types of level $`i` over $`A`
*
  * $`\Gamma \vdash A \equiv B\;\mathsf{type}`
  * the types $`A` and $`B` are definitionally equal
*
  * $`\Gamma \vdash t \equiv u : A`
  * $`t` and $`u` are definitionally equal elements of $`A`
:::

The family judgment is used by the eliminators and is explained
{ref "motive-universe"}[with induction on natural numbers].
