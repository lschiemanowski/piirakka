# Tartlet language specification

Status: initial specification for the Lean implementation in Piirakka.

Tartlet is a small dependently typed language with dependent functions, dependent
pairs, natural numbers, equality, atoms, a unit type, an empty type, and an
infinite hierarchy of universes. Type checking is bidirectional. Definitional
equality is computed by normalization by evaluation (NbE).

The language follows the Tartlet of David Christiansen's
[Checking Dependent Types with Normalization by Evaluation](https://davidchristiansen.dk/tutorials/nbe/),
section 7, with the universe hierarchy and elaboration behavior of the sibling
Python implementation in `../../pie`. The rules below specify the intended
language independently of its implementation in Lean. In particular, Tartlet's
universes are object-language terms, not Lean's own universes.

## Scope and conventions

The core language has explicit arguments, explicit binders, concrete universe
levels, and nonrecursive top-level definitions. It has no implicit arguments,
metavariables, holes, general recursion, universe polymorphism, cumulativity,
implicit lifting, or equality reflection.

The typing and equality rules apply to well-formed contexts and well-typed
terms. They do not specify the behavior of an evaluator invoked directly on
unchecked syntax. This specification states an implementation contract; it does
not constitute a proof of normalization, consistency, or checker soundness.

Throughout, $i,j\in\mathbb{N}$, $x$ ranges over variable names, and $a$ over
quoted symbols. $t[u/x]$ denotes capture-avoiding substitution.
Metavariables such as $A$, $B$, and $M$ stand for expressions or their evaluated
meanings as indicated by context. Metanotation such as $M(n)$ means semantic
application; it does not introduce extra surface syntax or require reparsing an
unannotated lambda in a synthesizing position.

## Syntax and binding

### Core expressions

::: {#eq-syntax .equation title="Core syntax"}
$$
\begin{aligned}
t,A,B \mathrel{::=}&\; x \mid \mathtt{U}_i
  \mid \texttt{(the}\;A\;t\texttt{)} \\
&\mid \texttt{(Pi ((}x\;A\texttt{))}\;B\texttt{)}
  \mid \texttt{(lambda (}x\texttt{)}\;t\texttt{)}
  \mid \texttt{(}t\;u\texttt{)} \\
&\mid \texttt{(Sigma ((}x\;A\texttt{))}\;B\texttt{)}
  \mid \texttt{(cons}\;t\;u\texttt{)} \\
&\mid \texttt{(car}\;t\texttt{)}
  \mid \texttt{(cdr}\;t\texttt{)} \\
&\mid \texttt{Nat} \mid \texttt{zero}
  \mid \texttt{(add1}\;t\texttt{)} \\
&\mid \texttt{(ind-Nat}\;t\;M\;b\;s\texttt{)} \\
&\mid \texttt{(=}\;A\;t\;u\texttt{)} \mid \texttt{same}
  \mid \texttt{(replace}\;p\;M\;b\texttt{)} \\
&\mid \texttt{Trivial} \mid \texttt{sole} \mid \texttt{Absurd}
  \mid \texttt{(ind-Absurd}\;p\;A\texttt{)} \\
&\mid \texttt{Atom} \mid \texttt{(quote}\;a\texttt{)}, \\
\mathit{form} \mathrel{::=}&\;t \mid \texttt{(define}\;x\;t\texttt{)}, \\
\mathit{program} \mathrel{::=}&\;\mathit{form}^{*}.
\end{aligned}
$$
:::

In the [core grammar](#eq-syntax), literal tokens are monospaced and
metavariables are italic. The star denotes a finite sequence of forms.

`Ui` denotes a token such as `U0`, `U1`, or `U27`, rather than an application.
Levels have no fixed maximum in the language.

The parameter of `Pi` or `Sigma` is bound in `B` but not in `A`. The parameter of
`lambda` is bound in its body. Binding is lexical. Inner binders may shadow outer
binders, and renaming a bound variable consistently preserves meaning. Quoted
symbols do not refer to variables and are unaffected by binder renaming.

Reader aliases and numeral expansion are specified in the
[frontend conventions](#appendix-frontend).

## Contexts and judgments

::: {#def-context .definition title="Contexts"}
A context is an ordered sequence of declarations of either kind:

$$
\begin{array}{ll}
x : A & \text{unknown local variable} \\
x : A := v & \text{transparent definition with its evaluated value}
\end{array}
$$

Types may depend on earlier entries. Each declaration's type must itself be a
type in some universe. Local binding extends the context with a fresh internal
identity even when a source name shadows an existing name. Looking up a source
name selects its nearest enclosing binding. Previously established dependencies
must continue to refer to the original binding.
:::

The [context definition](#def-context) fixes the binding identities used by
evaluation, substitution, and comparison of normal forms.

The rules use conventional mathematical notation for the S-expression syntax:

| Mathematical notation | Surface syntax |
| --- | --- |
| $\mathcal{U}_i$ | `Ui` |
| $\Pi(x:A).\,B$ | `(Pi ((x A)) B)` |
| $\Sigma(x:A).\,B$ | `(Sigma ((x A)) B)` |
| $\lambda x.\,t$ | `(lambda (x) t)` |
| $f\,u$ | `(f u)` |
| $(t:A)$ | `(the A t)` |
| $\langle a,d\rangle$ | `(cons a d)` |
| $a =_A b$ | `(= A a b)` |

Primitive type and constructor names use upright mathematical text, such as
$\mathsf{Nat}$ and $\mathsf{zero}$. Other eliminators use their surface names
with parenthesized operands, for example $\mathsf{replace}(p;M;v)$.
The notation $S \Downarrow v$ means evaluation to the semantic value $v$ in the
current context. Type and family formation retain explicit level indices.

The specification uses these judgments:

| Judgment | Meaning |
| --- | --- |
| $\Gamma \vdash t \Rightarrow A$ | $t$ synthesizes type $A$ |
| $\Gamma \vdash t \Leftarrow A$ | $t$ checks against expected type $A$ |
| $\Gamma \vdash A\;\mathsf{type}_i$ | $A$ synthesizes a type that evaluates to $\mathcal{U}_i$ |
| $\Gamma \vdash M\;\mathsf{family}_i(A)$ | $M$ is a family over $A$ with codomain universe $\mathcal{U}_i$ |
| $\Gamma \vdash A \equiv B\;\mathsf{type}$ | Well-formed types $A$ and $B$ are definitionally equal |
| $\Gamma \vdash t \equiv u : A$ | Terms $t$ and $u$ are definitionally equal at $A$ |

All type shapes mentioned in rules, such as `Pi`, `Sigma`, `=`, and `Ui`, are
inspected after evaluation and unfolding definitions. An expected type can be a
computed type or an alias; its source syntax need not be a type constructor.

The type-formation helper is defined by:

::: {#rule-type .rule title="Type"}
$$
\frac{\Gamma \vdash A \Rightarrow S \qquad S \Downarrow \mathcal{U}_i}
     {\Gamma \vdash A\;\mathsf{type}_i}
\quad (\mathrm{Type})
$$
:::

There is no distinguished largest universe and no fixed universe against which
all types are checked.

## General typing rules

Variables and definitions synthesize their declared types:

::: {#rule-var .rule title="Var"}
$$
\frac{\operatorname{lookupType}(\Gamma,x)=A}
     {\Gamma \vdash x \Rightarrow A}
\quad (\mathrm{Var})
$$
:::

Here $\operatorname{lookupType}$ returns the type of the nearest binding,
whether it is a local declaration or a definition.

An annotation checks its body and synthesizes the annotated type:

::: {#rule-ann .rule title="Ann"}
$$
\frac{\Gamma \vdash A\;\mathsf{type}_i \qquad \Gamma \vdash t \Leftarrow A}
     {\Gamma \vdash (t:A) \Rightarrow A}
\quad (\mathrm{Ann})
$$
:::

For a synthesizing expression, checking falls back to exact type conversion:

::: {#rule-conv .rule title="Conv"}
$$
\frac{\Gamma \vdash t \Rightarrow A \qquad \Gamma \vdash A \equiv B\;\mathsf{type}}
     {\Gamma \vdash t \Leftarrow B}
\quad (\mathrm{Conv})
$$
:::

The checking rules for introduction forms below take priority over this fallback.
Lambdas, pairs, `zero`, `add1`, `same`, `sole`, and quoted atoms have no general
synthesis rule. They require an expected type, an annotation, or the special
family-checking rule for motive lambdas.

Rule [Conv](#rule-conv) uses the [conversion criterion](#eq-conversion)
and never changes a universe level or inserts a lift.

## Universes and primitive types

::: {#rule-universe .rule title="Universe"}
$$
\frac{}{\Gamma \vdash \mathcal{U}_i \Rightarrow \mathcal{U}_{i+1}}
\quad (\mathrm{Universe})
$$
:::

::: {#rule-primitive .rule title="Primitive"}
$$
\frac{K \in \{\mathsf{Nat},\mathsf{Atom},\mathsf{Trivial},\mathsf{Absurd}\}}
     {\Gamma \vdash K \Rightarrow \mathcal{U}_0}
\quad (\mathrm{Primitive})
$$
:::

The hierarchy is non-cumulative. For example,
$\mathsf{Nat} \Leftarrow \mathcal{U}_0$ succeeds and
$\mathsf{Nat} \Leftarrow \mathcal{U}_1$ fails.
$\mathcal{U}_0 \Leftarrow \mathcal{U}_1$ succeeds, whereas
$\mathcal{U}_0 \Leftarrow \mathcal{U}_0$ and
$\mathcal{U}_0 \Leftarrow \mathcal{U}_2$ fail.
The level of a type must be established by synthesis; implementations must not
guess membership in a larger universe merely because it is available.

## Dependent functions

::: {#rule-pi .rule title="Pi"}
$$
\frac{\Gamma \vdash A\;\mathsf{type}_i \qquad \Gamma,x:A \vdash B\;\mathsf{type}_j}
     {\Gamma \vdash \Pi(x:A).\,B \Rightarrow \mathcal{U}_{\max(i,j)}}
\quad (\mathrm{Pi})
$$
:::

::: {#rule-lam .rule title="Lam"}
$$
\frac{\Gamma,x:A \vdash t \Leftarrow B}
     {\Gamma \vdash \lambda x.\,t \Leftarrow \Pi(x:A).\,B}
\quad (\mathrm{Lam})
$$
:::

::: {#rule-app .rule title="App"}
$$
\frac{\Gamma \vdash f \Rightarrow \Pi(x:A).\,B \qquad \Gamma \vdash u \Leftarrow A}
     {\Gamma \vdash f\,u \Rightarrow B[u/x]}
\quad (\mathrm{App})
$$
:::

The source lambda parameter and the expected function's parameter may have
different names. Rule [Lam](#rule-lam) aligns their binding identities before checking the body.
Application evaluates the checked argument to instantiate the codomain family.

A function whose domain is `U0` accepts small types such as `Nat`. It cannot
accept `U0`, whose type is `U1`. Such functions are fixed at their written
universe levels.

## Dependent pairs

::: {#rule-sigma .rule title="Sigma"}
$$
\frac{\Gamma \vdash A\;\mathsf{type}_i \qquad \Gamma,x:A \vdash B\;\mathsf{type}_j}
     {\Gamma \vdash \Sigma(x:A).\,B \Rightarrow \mathcal{U}_{\max(i,j)}}
\quad (\mathrm{Sigma})
$$
:::

::: {#rule-pair .rule title="Pair"}
$$
\frac{\Gamma \vdash a \Leftarrow A \qquad \Gamma \vdash d \Leftarrow B[a/x]}
     {\Gamma \vdash \langle a,d\rangle \Leftarrow \Sigma(x:A).\,B}
\quad (\mathrm{Pair})
$$
:::

::: {#rule-car .rule title="Car"}
$$
\frac{\Gamma \vdash p \Rightarrow \Sigma(x:A).\,B}
     {\Gamma \vdash \mathsf{car}(p) \Rightarrow A}
\quad (\mathrm{Car})
$$
:::

::: {#rule-cdr .rule title="Cdr"}
$$
\frac{\Gamma \vdash p \Rightarrow \Sigma(x:A).\,B}
     {\Gamma \vdash \mathsf{cdr}(p) \Rightarrow B[\mathsf{car}(p)/x]}
\quad (\mathrm{Cdr})
$$
:::

Both pair checking and second projection instantiate the family using the
semantic first component. Its printed or eta-expanded form is not substituted
back into source and rechecked to determine the second component's type.

## Natural numbers and induction

::: {#rule-zero .rule title="Zero"}
$$
\frac{}{\Gamma \vdash \mathsf{zero} \Leftarrow \mathsf{Nat}}
\quad (\mathrm{Zero})
$$
:::

::: {#rule-add1 .rule title="Add1"}
$$
\frac{\Gamma \vdash n \Leftarrow \mathsf{Nat}}
     {\Gamma \vdash \mathsf{add1}(n) \Leftarrow \mathsf{Nat}}
\quad (\mathrm{Add1})
$$
:::

Induction uses a family `M` over `Nat`. Define its step type by:

$$
\operatorname{Step}(M)
= \Pi(k:\mathsf{Nat}).\,\Pi(ih:M(k)).\,M(\mathsf{add1}(k)).
$$

Here $\mathsf{add1}(k)$ is metanotation for the successor value. The induction rule is:

::: {#rule-ind-nat .rule title="Ind-Nat"}
$$
\frac{\begin{gathered}
  \Gamma \vdash n \Leftarrow \mathsf{Nat}
  \qquad \Gamma \vdash M\;\mathsf{family}_i(\mathsf{Nat}) \\
  \Gamma \vdash b \Leftarrow M(\mathsf{zero})
  \qquad \Gamma \vdash s \Leftarrow \operatorname{Step}(M)
\end{gathered}}
{\Gamma \vdash \mathsf{ind\text{-}Nat}(n;M;b;s) \Rightarrow M(n)}
\quad (\mathrm{Ind\text{-}Nat})
$$
:::

The step receives the predecessor and the induction hypothesis, in that order.
The motive universe `i` is unrestricted. In particular, induction may compute
types, including universes. A motive returning `U1` has codomain universe `U2`,
because `U1 : U2`.

### Inferring the universe of a motive

The auxiliary family judgment has two algorithmic cases:

::: {#rule-family-lam .rule title="Family-Lam"}
$$
\frac{\Gamma,x:A \vdash B\;\mathsf{type}_i}
     {\Gamma \vdash \lambda x.\,B\;\mathsf{family}_i(A)}
\quad (\mathrm{Family\text{-}Lam})
$$
:::

::: {#rule-family-synth .rule title="Family-Synth"}
$$
\frac{\begin{gathered}
  M \text{ is not a syntactic lambda} \\
  \Gamma \vdash M \Rightarrow \Pi(x:D).\,C
  \qquad \Gamma \vdash D \equiv A\;\mathsf{type} \\
  C[\widehat{x}/x] \Downarrow \mathcal{U}_i
\end{gathered}}
{\Gamma \vdash M\;\mathsf{family}_i(A)}
\quad (\mathrm{Family\text{-}Synth})
$$
:::

In the last premise, $\widehat{x}$ is a fresh neutral of type $A$ used to open
the codomain family; evaluation takes place in that extended environment.

Rules [Family-Lam](#rule-family-lam) and [Family-Synth](#rule-family-synth)
infer one concrete level for the family, without trying successively
larger universes. A named or annotated motive must synthesize a function whose
domain matches `A` and whose opened codomain evaluates to a universe. A direct
lambda may instead infer the level from its body's synthesized type. Thus
checking-only motive lambdas are supported without giving all lambdas a general
synthesis rule.

## Equality and transport

Equality types have two endpoints of the same type:

::: {#rule-eq .rule title="Eq"}
$$
\frac{\Gamma \vdash A\;\mathsf{type}_i \qquad
      \Gamma \vdash a \Leftarrow A \qquad \Gamma \vdash b \Leftarrow A}
     {\Gamma \vdash a =_A b \Rightarrow \mathcal{U}_i}
\quad (\mathrm{Eq})
$$
:::

::: {#rule-same .rule title="Same"}
$$
\frac{\Gamma \vdash a \equiv b : A}
     {\Gamma \vdash \mathsf{same} \Leftarrow a =_A b}
\quad (\mathrm{Same})
$$
:::

`same` carries no explicit endpoint. The expected equality type supplies both
endpoints, and they must be definitionally equal. A proof variable of type
`(= A a b)` does not itself make `a` and `b` definitionally equal.

Transport moves a term from the family at the left endpoint to the family at
the right endpoint:

::: {#rule-replace .rule title="Replace"}
$$
\frac{\begin{gathered}
  \Gamma \vdash p \Rightarrow a =_A b
  \qquad \Gamma \vdash M\;\mathsf{family}_i(A) \\
  \Gamma \vdash v \Leftarrow M(a)
\end{gathered}}
{\Gamma \vdash \mathsf{replace}(p;M;v) \Rightarrow M(b)}
\quad (\mathrm{Replace})
$$
:::

The equality proof must synthesize its type. For example, a literal `same` in
this position needs an annotation. The motive may live in any universe,
independently of the universe containing `A`.

## Unit empty type and atoms

::: {#rule-sole .rule title="Sole"}
$$
\frac{}{\Gamma \vdash \mathsf{sole} \Leftarrow \mathsf{Trivial}}
\quad (\mathrm{Sole})
$$
:::

::: {#rule-ind-absurd .rule title="Ind-Absurd"}
$$
\frac{\Gamma \vdash p \Leftarrow \mathsf{Absurd}
      \qquad \Gamma \vdash A\;\mathsf{type}_i}
     {\Gamma \vdash \mathsf{ind\text{-}Absurd}(p;A) \Rightarrow A}
\quad (\mathrm{Ind\text{-}Absurd})
$$
:::

::: {#rule-quote .rule title="Quote"}
$$
\frac{}{\Gamma \vdash \mathsf{quote}(a) \Leftarrow \mathsf{Atom}}
\quad (\mathrm{Quote})
$$
:::

`Absurd` has no introduction form. Its eliminator accepts a target type in any
universe; the target is a type, rather than a function from an impossible value.
Atoms are uninterpreted symbols with equality determined by their symbol names
after reader alias normalization. The language has no atom eliminator.

## Evaluation and computation

Evaluation uses lexical environments. A lambda evaluates to a closure containing
its body and environment. `Pi` and `Sigma` evaluate their domains and retain
closures for their dependent families. An annotation evaluates to its body;
its type has already been validated by the checker.

Unknown local variables evaluate to typed neutral variables. Definitions evaluate
to their stored values. Functions and eliminators compute when their input
exposes a suitable constructor; otherwise they preserve a typed neutral
computation. Type checking evaluates types before inspecting their constructors.

The following equations describe computation on well-typed, elaborated terms.
The symbol $\longmapsto$ denotes a computation step.

::: {#eq-computation .equation title="Computation"}
$$
\begin{aligned}
(t:A) &\longmapsto t, \\
(\lambda x.\,t)\,u &\longmapsto t[u/x], \\
\mathsf{car}(\langle a,d\rangle) &\longmapsto a, \\
\mathsf{cdr}(\langle a,d\rangle) &\longmapsto d, \\
\mathsf{ind\text{-}Nat}(\mathsf{zero};M;b;s) &\longmapsto b, \\
\mathsf{ind\text{-}Nat}(\mathsf{add1}(n);M;b;s)
  &\longmapsto s\,n\,(\mathsf{ind\text{-}Nat}(n;M;b;s)), \\
\mathsf{replace}((\mathsf{same}:a=_A a);M;v) &\longmapsto v, \\
x &\longmapsto v \qquad (x:A:=v\text{ in }\Gamma).
\end{aligned}
$$
:::

The displayed transport annotation identifies the type of `same`; annotations
are erased during evaluation. More generally, transport computes on any proof
whose value is `same`, with definitionally equal endpoints. There is no reduction
on an unknown equality proof and no constructor reduction for `ind-Absurd`.

The [computation equations](#eq-computation) are type-directed semantic equations.
They do not require every
intermediate expression, after erasing annotations, to synthesize a type when
submitted afresh as surface syntax.

### Values and neutral computations

The semantic domain must distinguish:

- Function and pair types with dependent family closures, lambda closures, and
  pair values.
- The four primitive type values, universe values with explicit levels, zero,
  successors, equality types with semantic endpoints, `same`, `sole`, and atoms.
- Neutral values carrying both a semantic type and a blocked computation.

::: {#def-neutrals .definition title="Neutrals and typed semantic operands"}
A neutral computation $q$ records an elimination blocked on an unknown value.
Each stored operand $w=\langle A;v\rangle_{\mathrm{nf}}$ pairs a semantic value
$v$ with its semantic type $A$; it is not an object-language pair or syntax.
:::

::: {#eq-neutrals .equation title="Neutral forms"}
$$
\begin{aligned}
q \mathrel{::=}&\;x \mid \operatorname{app}(q,w)
  \mid \operatorname{car}(q) \mid \operatorname{cdr}(q) \\
&\mid \operatorname{indNat}_i(q,w_M,w_b,w_s) \\
&\mid \operatorname{replace}_i(q,w_M,w_b)
  \mid \operatorname{indAbsurd}_i(q,w_A), \\
w \mathrel{::=}&\;\langle A;v\rangle_{\mathrm{nf}}.
\end{aligned}
$$
:::

The [neutral grammar](#eq-neutrals) uses the typed operands of the
[neutral definition](#def-neutrals) to retain the information needed for read-back.

For example, applying a neutral function of type $\Pi(x:A).\,B$ to a value $u$
produces a neutral result of type $B[u/x]$ and stores the argument together with
type $A$. The types of neutral projections follow rules
[Car](#rule-car) and [Cdr](#rule-cdr).

The index $i$ records the universe of the motive, or of the target type for empty
elimination. Evaluation and neutral read-back preserve it. The stored induction
and transport motives have type $\Pi(x:A).\,\mathcal{U}_i$; the stored empty
eliminator target has type $\mathcal{U}_i$.
The [elaboration requirements](#appendix-elaboration) describe how these indices
are supplied by the checker.

## Normalization and definitional equality

Normalization first evaluates and then reads values back into syntax. Read-back
is type directed and also traverses suspended families, so it normalizes under
binders. It must generate names that cannot capture any free variable.

::: {#def-read-back .definition title="Typed read-back"}
Write $R_\Gamma(A,v)$ for term read-back at semantic type $A$, $Q_\Gamma(A)$
for read-back of a semantic type, and $N_\Gamma(q)$ for neutral read-back.
Semantic function and pair types are written $\Pi(A,B)$ and $\Sigma(A,B)$,
where $B$ is a family closure. In the equations below, $\widehat{x}:A$ is a
fresh typed neutral, and $a=\mathsf{car}(p)$ in the dependent pair case.
:::

::: {#eq-read-back .equation title="Term read-back"}
$$
\begin{aligned}
R_\Gamma(\mathsf{Nat},\mathsf{zero})
  &= \mathsf{zero}, \\
R_\Gamma(\mathsf{Nat},\mathsf{add1}(v))
  &= \mathsf{add1}(R_\Gamma(\mathsf{Nat},v)), \\
R_\Gamma(\Pi(A,B),f)
  &= \lambda x.\,R_{\Gamma,x:A}(B(\widehat{x}),f(\widehat{x})), \\
R_\Gamma(\Sigma(A,B),p)
  &= \langle R_\Gamma(A,a),R_\Gamma(B(a),\mathsf{cdr}(p))\rangle, \\
R_\Gamma(\mathsf{Trivial},v)
  &= \mathsf{sole}, \\
R_\Gamma(\mathsf{Absurd},\operatorname{neutral}(\mathsf{Absurd},q))
  &= (N_\Gamma(q):\mathsf{Absurd}), \\
R_\Gamma(a=_A b,\mathsf{same})
  &= \mathsf{same}, \\
R_\Gamma(\mathsf{Atom},\mathsf{quote}(a))
  &= \mathsf{quote}(a), \\
R_\Gamma(\mathcal{U}_i,A)
  &= Q_\Gamma(A), \\
R_\Gamma(A,\operatorname{neutral}(A,q))
  &= N_\Gamma(q) \qquad\text{otherwise}.
\end{aligned}
$$
:::

In [term read-back](#eq-read-back), the function, pair, and unit cases take
priority over the final neutral case.
Consequently, read-back eta-expands neutral functions and pairs and sends every
inhabitant of `Trivial` to `sole`.

Type read-back preserves universe levels and reconstructs `Pi`, `Sigma`, equality,
primitive types, and neutral types. To read a dependent type's body it applies
the family closure to a fresh neutral. Equality endpoints are read at their
underlying type. Type read-back does not assume all types inhabit `U0`, and
quoting a type is not itself a check of universe membership.

Neutral read-back recursively reconstructs its eliminator or application and
reads each stored operand at its stored type. The target of a neutral
`ind-Absurd` is reconstructed with an `Absurd` annotation. This retains the
empty-type equality rule when an impossible value is nested in an eliminator.

### Comparing normal forms

::: {#def-normal-comparison .definition title="Comparison of normal forms"}
Let $\approx_{\mathrm{nf}}$ compare normal forms structurally, modulo bound-variable renaming and
this additional rule:

$$
(t:\mathsf{Absurd}) \approx_{\mathrm{nf}} (u:\mathsf{Absurd}).
$$

This rule applies recursively wherever such subexpressions occur. Free variables
must have the same binding identity, explicit universe terms `Ui` must have the
same level, and quoted symbols must be equal. Comparison ignores source locations
and the inferred universe indices attached to eliminators. Read-back preserves
those indices in elaborated terms, and checking source infers them anew. This
comparison includes more than alpha-equivalence because of the `Absurd` rule.
:::

::: {#def-conversion .definition title="Definitional equality"}
Definitional equality compares the [typed read-back](#def-read-back) of
evaluated terms using [normal-form comparison](#def-normal-comparison).
The comparisons presuppose well-typed operands and well-formed types.
:::

::: {#eq-conversion .equation title="Conversion by normalization"}
$$
\begin{aligned}
\Gamma \vdash t \equiv u : A
&\iff R_\Gamma(A,\lbrack\!\lbrack t\rbrack\!\rbrack_\Gamma)
      \approx_{\mathrm{nf}} R_\Gamma(A,\lbrack\!\lbrack u\rbrack\!\rbrack_\Gamma), \\
\Gamma \vdash A \equiv B\;\mathsf{type}
&\iff Q_\Gamma(\lbrack\!\lbrack A\rbrack\!\rbrack_\Gamma)
      \approx_{\mathrm{nf}} Q_\Gamma(\lbrack\!\lbrack B\rbrack\!\rbrack_\Gamma).
\end{aligned}
$$
:::

Here $\lbrack\!\lbrack t\rbrack\!\rbrack_\Gamma$ denotes evaluation in the environment of
$\Gamma$, and $A$ in term read-back denotes its semantic value.

The [conversion criterion](#eq-conversion) implements beta computation,
unfolding of definitions, and the following eta
equalities:

::: {#eq-eta .equation title="Eta equalities"}
$$
\begin{aligned}
f &\equiv \lambda x.\,f\,x : \Pi(x:A).\,B
  && (x\text{ fresh}), \\
p &\equiv \langle\mathsf{car}(p),\mathsf{cdr}(p)\rangle : \Sigma(x:A).\,B, \\
t &\equiv \mathsf{sole} : \mathsf{Trivial}, \\
t &\equiv u : \mathsf{Absurd}.
\end{aligned}
$$
:::

There is no general equality-proof irrelevance rule: two neutral proofs of the
same equality type are not automatically definitionally equal. There is no rule
equating distinct atoms, distinct universe levels, or distinct natural numbers.
No commuting conversions beyond the specified read-back comparison are required.

## Programs and observable results

Top-level forms are processed sequentially. For `(define x t)`, the checker
synthesizes a type for `t`, evaluates the elaborated term, and extends the context
with a transparent definition. The name must not already exist in the top-level
context and is not in scope in its own body. Forward references and recursive
definitions are rejected. Local lambda parameters may still shadow definitions.

A definition produces no expression result. A top-level expression synthesizes
its type and produces an annotated normal form:

::: {#eq-result .equation title="Observable result"}
$$
\bigl(R_\Gamma(A,v):Q_\Gamma(A)\bigr).
$$
:::

Here $A$ is its evaluated synthesized type and $v$ its evaluated value.
The notation follows [typed read-back](#def-read-back).
The [frontend conventions](#appendix-frontend) specify printing.

A submission containing multiple forms is atomic. If reading, typing, evaluation,
or result construction fails, the session retains its previous context and
publishes no successful result from that submission. On success, its definitions
and expression results are committed together. Error wording and the terminal's
editing behavior are outside the language contract.

## Conformance examples {.newpage}

Each block below is an independent submission in an empty context. `expect`
comments give expression results in constructor notation, modulo binder names.
`reject` comments indicate submissions that must fail. These examples use core
syntax rather than the optional numeral convenience.

### Universe levels

```tartlet
Nat
U
U1
(the U1 U0)
; expect: (the U0 Nat)
; expect: (the U1 U0)
; expect: (the U2 U1)
; expect: (the U1 U0)
```

```tartlet
(the U0 U0)
; reject: a universe does not inhabit itself
```

```tartlet
(the U1 Nat)
; reject: universes are not cumulative
```

```tartlet
(Pi ((A U0)) A)
(Sigma ((n Nat)) U1)
(= U0 Nat Nat)
; expect: (the U1 (Pi ((A U0)) A))
; expect: (the U2 (Sigma ((n Nat)) U1))
; expect: (the U1 (= U0 Nat Nat))
```

### Dependent functions and pairs

```tartlet
(define id
  (the (Pi ((A U0)) (Pi ((x A)) A))
    (lambda (A) (lambda (x) x))))
(id Nat (add1 zero))
(the (Sigma ((A U0)) A) (cons Nat zero))
; expect: (the Nat (add1 zero))
; expect: (the (Sigma ((A U0)) A) (cons Nat zero))
```

```tartlet
(define id
  (the (Pi ((A U0)) (Pi ((x A)) A))
    (lambda (A) (lambda (x) x))))
(id U0 Nat)
; reject: id requires a type in U0 and U0 inhabits U1
```

```tartlet
zero
; reject: a checking-only constructor needs an expected type
```

### Equality and higher universe elimination

```tartlet
(the (= Nat zero zero) same)
(replace (the (= Nat zero zero) same) (lambda (_) Nat) (add1 zero))
(ind-Nat (add1 zero) (lambda (_) U1) U0
  (lambda (pred) (lambda (ih) U0)))
; expect: (the (= Nat zero zero) same)
; expect: (the Nat (add1 zero))
; expect: (the U1 U0)
```

```tartlet
(the (= Nat zero (add1 zero)) same)
; reject: the endpoints are not definitionally equal
```

### Eta equality and blocked computations

```tartlet
(the (Pi ((x Trivial)) (= Trivial x sole)) (lambda (x) same))
(the (Pi ((x Absurd)) (Pi ((y Absurd)) (= Absurd x y)))
  (lambda (x) (lambda (y) same)))
; expect: (the (Pi ((x Trivial)) (= Trivial sole sole)) (lambda (x) same))
; expect: (the (Pi ((x Absurd)) (Pi ((y Absurd)) (= Absurd (the Absurd x) (the Absurd y)))) (lambda (x) (lambda (y) same)))
```

```tartlet
(the (Pi ((n Nat)) U1)
  (lambda (n)
    (ind-Nat n (lambda (_) U1) U0
      (lambda (pred) (lambda (ih) U0)))))
; expect: (the (Pi ((n Nat)) U1) (lambda (n) (ind-Nat n (lambda (_) U1) U0 (lambda (pred) (lambda (ih) U0)))))
```

Conformance also requires capture-free normalization under shadowing, exact
domain checking for motives, and rejection of duplicate definitions. A normalized
annotated result must be accepted when submitted again in the same context and
must normalize to an equivalent result. Implementations must retain this property
for neutral induction, transport, and empty elimination at higher universes.

## Frontend conventions {#appendix-frontend .appendix}

### Reader conventions

Source consists of S-expressions. Whitespace separates tokens, and a semicolon
starts a comment extending to the end of the line. Identifiers are nonempty
symbol tokens excluding keywords and universe tokens. Symbols contain no
whitespace, parentheses, apostrophes, or semicolons.

The reader accepts these alternate spellings:

| Input | Canonical meaning |
| --- | --- |
| `Pi`, `Π` | Dependent function binder |
| `Sigma`, `Σ` | Dependent pair binder |
| `lambda`, `λ` | Lambda binder |
| `U` | `U0` |
| `U01` | `U1` |
| `'a` | `(quote a)` |
| `(f a b)` | `((f a) b)` |

Applications associate to the left. Binders introduce exactly one parameter;
multiple parameters require nested binders. Parentheses do not provide an
extra grouping form: `(f)` and `()` are malformed.

All constructor names, `define`, `the`, the binder spellings, `quote`, and every
token consisting of `U` followed by one or more ASCII decimal digits are
reserved. `U` itself is reserved. A keyword cannot be used as a binder or
definition name, but can be quoted. For compatibility with the Python reader,
the aliases `Pi`, `Sigma`, and `lambda` are canonicalized even inside quotes.
Universe aliases inside quotes remain symbols: `'U` and `'U0` are distinct atoms.

`define` is allowed only at the top level. Every constructor has exactly the
arity shown in the grammar. A keyword with malformed arguments is a syntax
error rather than an ordinary application.

### Decimal numeral convenience

The interactive frontend accepts a nonnegative ASCII decimal numeral `n` as
sugar for `(the Nat numeral(n))`, where:

::: {#eq-numerals .equation title="Numeral expansion"}
$$
\begin{aligned}
\operatorname{numeral}(0) &= \mathsf{zero}, \\
\operatorname{numeral}(n+1) &= \mathsf{add1}(\operatorname{numeral}(n)).
\end{aligned}
$$
:::

This annotation makes decimal literals synthesize `Nat`. Constructor syntax
`zero` and `(add1 t)` remains checking-only. Numeral expansion is a frontend
operation, separate from the core grammar and checker. It does not expand
quoted data: `'23` is an atom. A frontend using this convenience treats numeric
tokens as numerals rather than variable names. The [conformance examples](#conformance-examples)
use constructor syntax and do not require this convenience.

### Printing

Printed universes always show explicit levels; binders may use the canonical
Unicode spellings. A frontend may abbreviate concrete natural constructors as
decimals. Fresh binder names and whitespace are not semantically significant.

## Reference implementation map {#appendix-reference}

### Elaboration metadata {#appendix-elaboration}

The checker elaborates each eliminator with its inferred motive level. For
`ind-Absurd`, this is the level of its target type. These indices are internal
annotations, omitted from surface syntax. They must be computed anew when source
is checked; callers cannot override typing by supplying a claimed level.

### Python reference files

The sibling Python implementation provides concrete regression cases for this
contract:

| Concern | Reference files relative to this document |
| --- | --- |
| Syntax and reader | [syntax.py](../../pie/src/pie/syntax.py), [parser.py](../../pie/src/pie/parser.py), [sexpr.py](../../pie/src/pie/sexpr.py) |
| Contexts and elaboration | [context.py](../../pie/src/pie/context.py), [checker.py](../../pie/src/pie/checker.py) |
| Values and computation | [values.py](../../pie/src/pie/values.py), [evaluator.py](../../pie/src/pie/evaluator.py) |
| Read-back and comparison | [normalize.py](../../pie/src/pie/normalize.py), [alpha.py](../../pie/src/pie/alpha.py) |
| Programs and sessions | [program.py](../../pie/src/pie/program.py), [session.py](../../pie/src/pie/session.py) |
| Universe regressions | [test_universes.py](../../pie/tests/test_universes.py) |
| Tartlet regressions | `../../pie/tests/test_tartlet_*.py` |

Implementation choices such as names versus indices, closure representation,
and the representation of recursive computations do not change these rules.
Such choices belong in implementation documentation.
