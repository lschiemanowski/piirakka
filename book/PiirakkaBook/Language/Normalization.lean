import PiirakkaBook.Examples
import PiirakkaBook.Language.FirstSession

open Verso.Genre Manual
open PiirakkaBook

#doc (Manual) "Normalization and definitional equality" =>
%%%
tag := "definitional-equality"
%%%

Every section so far has spoken of normal forms and of definitional
equality, and has relied on the examples to say what they are. This section
defines them. An expression is normalized in two stages. *Evaluation* turns
it into a value, and *read-back* turns the value into an expression again.
Two expressions are definitionally equal when the results agree.

# Values

A value is what evaluation produces. There are four kinds.

* A constructor applied to values: `zero`, the successor of a value, a pair
  of two values, `same`, `sole`, or a quoted symbol.
* A function value. It consists of the body of a `lambda`, which has not
  been evaluated, and the values of the names that the body uses.
* A type value. The primitive types and the universes are values. In the
  value of a `Pi` or `Sigma` the domain is a value and the codomain is kept
  like the body of a function. In the value of an equality type the type
  and both sides are values.
* A neutral value, which is a computation that cannot proceed.

A *neutral* value is a variable, or an eliminator whose target is neutral.
That covers the application of a neutral function, `car` or `cdr` of a
neutral pair, `ind-Nat` with a neutral target, `replace` with a neutral
proof, and `ind-Absurd`. The other operands of such an eliminator are
values. A neutral value is stored with its type.

# Evaluation

Evaluation computes the value of an expression in which every name has a
value. A defined name has the value of its definition. A name bound by an
enclosing `lambda`, `Pi`, or `Sigma` has a neutral variable as its value.

The computation rules of the previous sections are the rules of
evaluation.

$$`\begin{aligned}(t:A) &\longmapsto t \\ (\lambda x.\,t)\,u &\longmapsto t[u/x] \\ \mathsf{car}(\langle a,d\rangle) &\longmapsto a \\ \mathsf{cdr}(\langle a,d\rangle) &\longmapsto d \\ \mathsf{ind\text{-}Nat}(\mathsf{zero};M;b;s) &\longmapsto b \\ \mathsf{ind\text{-}Nat}(\mathsf{add1}(n);M;b;s) &\longmapsto s\;n\;(\mathsf{ind\text{-}Nat}(n;M;b;s)) \\ \mathsf{replace}(\mathsf{same};M;v) &\longmapsto v \\ x &\longmapsto v \qquad \text{when } x \text{ is defined as } v\end{aligned}`

An eliminator evaluates its target first. If the target is a constructor,
the matching rule applies. If the target is neutral, the result is a
neutral value. There is no third case for an expression that the checker
has accepted, because a target of the right type is one or the other.

Evaluation does not enter the body of a `lambda` or the codomain of a `Pi`
or `Sigma`. It stops at the function value. A body is evaluated when the
function is applied, with the argument as the value of the parameter.

# Read-back

Read-back turns a value into an expression in normal form. It needs the
type of the value. Write $`R(A, v)` for the normal form of the value $`v`
at the type $`A`, $`Q(A)` for the normal form of a type, and $`N(q)` for
that of a neutral value $`q`.

$$`\begin{aligned}R(\mathsf{Nat}, \mathsf{zero}) &= \mathsf{zero} \\ R(\mathsf{Nat}, \mathsf{add1}(v)) &= \mathsf{add1}(R(\mathsf{Nat}, v)) \\ R(\Pi(x:A).\,B,\; f) &= \lambda x.\,R(B,\; f\,x) \\ R(\Sigma(x:A).\,B,\; p) &= \langle R(A, \mathsf{car}(p)),\; R(B[\mathsf{car}(p)/x], \mathsf{cdr}(p))\rangle \\ R(\mathsf{Trivial}, v) &= \mathsf{sole} \\ R(\mathsf{Absurd}, q) &= (N(q) : \mathsf{Absurd}) \\ R(a =_A b,\; \mathsf{same}) &= \mathsf{same} \\ R(\mathsf{Atom}, \mathsf{quote}(a)) &= \mathsf{quote}(a) \\ R(\mathcal{U}_i, A) &= Q(A) \\ R(A, q) &= N(q) \qquad \text{in all other cases, for a neutral } q\end{aligned}`

The line for function types is where normalization goes under a binder.
The function value $`f` is applied to a fresh variable $`x`, which makes
its body compute, and the result is read back at the codomain. The outcome
is a `lambda` whatever $`f` was.

The lines for function types, pair types, and `Trivial` do not look at the
value. They apply to a neutral value as well, and the last line is used
only when none of them fits. These three lines are the source of the
rules $`f \equiv \lambda x.\,f\,x`,
$`p \equiv \langle\mathsf{car}(p),\mathsf{cdr}(p)\rangle`, and
$`t \equiv \mathsf{sole}` of the earlier sections.

```tartlet (output := "(the (Pi ((x0 Trivial)) Trivial) (lambda (x0) sole))")
(the (Pi ((x Trivial)) Trivial) (lambda (x) x))
```

The body of this function is a variable of type `Trivial`. Read back at
that type, it becomes `sole`.

Read-back of a type follows the shape of the type.

$$`\begin{aligned}Q(K) &= K \qquad \text{for } K \in \{\mathsf{Nat},\mathsf{Atom},\mathsf{Trivial},\mathsf{Absurd}\} \\ Q(\mathcal{U}_i) &= \mathcal{U}_i \\ Q(\Pi(x:A).\,B) &= \Pi(x:Q(A)).\,Q(B) \\ Q(\Sigma(x:A).\,B) &= \Sigma(x:Q(A)).\,Q(B) \\ Q(a =_A b) &= R(A, a) =_{Q(A)} R(A, b) \\ Q(q) &= N(q) \qquad \text{for a neutral } q\end{aligned}`

A universe keeps its level. In the lines for `Pi` and `Sigma` the codomain
$`B` is computed at a fresh variable $`x`, as the body of a function is.
The two sides of an equation are read back at the type of the equation.
The last line covers a type that is itself a blocked computation, such as
`(Tuple n)` for a variable `n`.

Read-back of a neutral value writes out the eliminator it stands for. Each
operand of such an eliminator, other than the neutral target, is a value
that was stored together with its type. Write $`\overline{w}` for the
normal form of an operand $`w` at its stored type.

$$`\begin{aligned}N(x) &= x \\ N(q\;w) &= N(q)\;\overline{w} \\ N(\mathsf{car}(q)) &= \mathsf{car}(N(q)) \\ N(\mathsf{cdr}(q)) &= \mathsf{cdr}(N(q)) \\ N(\mathsf{ind\text{-}Nat}(q;M;b;s)) &= \mathsf{ind\text{-}Nat}(N(q);\overline{M};\overline{b};\overline{s}) \\ N(\mathsf{replace}(q;M;v)) &= \mathsf{replace}(N(q);\overline{M};\overline{v}) \\ N(\mathsf{ind\text{-}Absurd}(q;A)) &= \mathsf{ind\text{-}Absurd}((N(q):\mathsf{Absurd});\overline{A})\end{aligned}`

The three functions $`R`, $`Q`, and $`N` refer to each other. Reading back
an operand with $`R` is what gives a motive or a step inside a neutral
`ind-Nat` its normal form. In the last line the target of `ind-Absurd` gets
the same annotation as a value of type `Absurd` in the first table.

# Two normalizations

The {ref "naturals"}[section on natural numbers] printed the normal forms
of two functions.

```tartlet (after := tour) (output := "(the (Pi ((x3 Nat)) Nat) (lambda (x3) (add1 x3)))\n(the (Pi ((x3 Nat)) Nat) (lambda (x3) (ind-Nat x3 (lambda (x4) Nat) 1 (lambda (x4) (lambda (x5) (add1 x5))))))")
(the (Pi ((n Nat)) Nat) (lambda (n) (plus 1 n)))
(the (Pi ((n Nat)) Nat) (lambda (n) (plus n 1)))
```

The two stages produce the first result as follows.

* Evaluation turns the `lambda` into a function value. Nothing in its body
  is computed.
* Read-back at the function type applies that value to a fresh variable
  `x3`. The body `(plus 1 x3)` is evaluated. `plus` is replaced by its
  definition, the two applications are computed, and the `ind-Nat` finds
  the target `1`. It takes one step and reaches the base, giving the value
  `add1` of the neutral variable `x3`.
* That value is read back at `Nat` as `(add1 x3)`, and the whole normal
  form is `(lambda (x3) (add1 x3))`.

For the second function, evaluation of the body `(plus x3 1)` reaches an
`ind-Nat` whose target is the neutral variable `x3`. The result is a
neutral value. Its operands are the values of the motive, the base, and
the step. Read-back writes the `ind-Nat` out again and reads back the
motive and the step at their function types, which produces the three
`lambda`s in the printed result.

# Comparing normal forms

Two normal forms are compared part by part. The names of bound variables do
not matter. Universe levels have to be the same, and quoted symbols have to
be the same symbol. There is one rule beyond this.

$$`(t : \mathsf{Absurd}) \approx (u : \mathsf{Absurd})`

Two annotations at `Absurd` always agree, whatever they contain, and
wherever in a normal form they occur. Read-back produces such an
annotation for every value of type `Absurd`, which is why any two elements
of `Absurd` are definitionally equal.

# Definitional equality

The two equality judgments can now be defined. Write
$`\lbrack\!\lbrack t \rbrack\!\rbrack` for the value of $`t`.

$$`\begin{aligned}\Gamma \vdash t \equiv u : A &\quad\text{when}\quad R(A, \lbrack\!\lbrack t \rbrack\!\rbrack) \approx R(A, \lbrack\!\lbrack u \rbrack\!\rbrack) \\ \Gamma \vdash A \equiv B\;\mathsf{type} &\quad\text{when}\quad Q(\lbrack\!\lbrack A \rbrack\!\rbrack) \approx Q(\lbrack\!\lbrack B \rbrack\!\rbrack)\end{aligned}`

The first is the premise of rule Same, and the second is the premise of
rule Conv. Both are applied to expressions that have already been checked.

The result that the interpreter prints is built from the same parts. For an
expression $`t` that synthesizes the type $`A`, it is the normal form of
the value annotated with the normal form of the type,
$`(R(A, \lbrack\!\lbrack t \rbrack\!\rbrack) : Q(A))`.

The two judgments define equality by a procedure. Two expressions are equal when
normalizing them gives the same result, and the method of normalizing in
two stages is known as *normalization by evaluation*. Many presentations
of type theory go the other way. They define equality declaratively, by
rules: one for each computation rule and each $`\eta` rule, and further
rules that make it reflexive, symmetric, and transitive and let it be used
inside a larger expression. Normalization is then a way to decide that
relation, and a theorem says that it does.

With the definition used here, no such rules are given. What definitional
equality includes, as listed below, is a consequence of how evaluation and
read-back work.

*In a future version of Piirakka, we aim to define definitional equality declaratively rather than by normalization by evaluation. Normalization will then be the method that decides it.*

Taken together, definitional equality includes

* the computation rules, anywhere inside an expression;
* the replacement of a defined name by its value;
* the four rules that come from read-back and comparison:

$$`\begin{aligned}f &\equiv \lambda x.\,f\,x : \Pi(x:A).\,B \\ p &\equiv \langle\mathsf{car}(p),\mathsf{cdr}(p)\rangle : \Sigma(x:A).\,B \\ t &\equiv \mathsf{sole} : \mathsf{Trivial} \\ t &\equiv u : \mathsf{Absurd}\end{aligned}`

It includes nothing else. An equation that needs induction, such as
`(plus n 1)` and `(add1 n)`, is not a definitional equality. Neither is the
equation between two proofs of the same statement.

```tartlet (error := "types or values do not agree")
(the (Pi ((a Nat))
       (Pi ((p (= Nat a a)))
         (Pi ((q (= Nat a a)))
           (= (= Nat a a) p q))))
  (lambda (a) (lambda (p) (lambda (q) same))))
```

The variables `p` and `q` are neutral values of an equality type. That
type has no line of its own for neutral values in the table of read-back,
so they are read back as `p` and `q`, and two different variables do not
agree. For `Trivial` the corresponding example was accepted, because
read-back at `Trivial` gives `sole` for both.

This definition presupposes that evaluation and read-back come to an end.
For expressions that the checker has accepted they do. That is one of the
theorems of the later chapters.
