import PiirakkaBook.Examples
import Tartlet.Proofs.LogicalRelation

open Verso.Genre Manual InlineLean
open Verso.Code.External
open PiirakkaBook

set_option verso.exampleProject ".."
set_option verso.exampleModule "Tartlet.Proofs.LogicalRelation"

#doc (Manual) "Normalization" =>
%%%
tag := "normalization-proof"
%%%

The {ref "normalization"}[theorem] says that an expression with a type
has a normal form. Its term evaluates to a value, and the value and the
type can be read back. The principle of the
{ref "soundness-proof"}[previous section] is of no use here, because it
cannot show that a function returns. This proof is by induction over the
typing derivation, and its difficulty is to find a statement that the
induction can carry.

Try to show, by induction over the derivation, that the term of a typed
expression has a value. Take an application `(f a)`. The induction
hypotheses give a value for `f` and a value for `a`. The value of the
application is the result of applying the first to the second, and that
runs the body of a closure. Nothing in the hypotheses speaks about that
body. It is not a part of the expression `(f a)`, and its derivation is
somewhere else.

The statement is too weak. For an expression of a function type it has
to say more than that there is a value. It has to say that the value
gives a result on every argument that it may meet.

The stronger statement is a relation that depends on the type. This
method is known as a *logical relation*. For each type there is a
relation between two values, and it is defined so that it says what the
induction needs.

* At `Nat`, two values are related when both are `zero`, when both are
  `add1` of related values, or when both are neutral and read back to
  equal normal forms.
* At a function type, two functions are related when they take related
  arguments to related results.

The second line is what the application needed. A related function gives
a result on every related argument, by definition.

The relation is between two values, and not a property of one. The goal
is that related values have the same normal form. This is needed for
the theorem, and it is also what the typing rules ask for wherever they
compare two types or two values by reading them back.

Every relation of the proof has two properties, and they are part of
its definition.

```anchor RelatedCandidate
structure RelatedCandidate {n : Nat} (leftType rightType : Value n) where
  holds : {m : Nat} → Renaming n m → Value m → Value m → Prop
  rename : ∀ {m k} {ρ : Renaming n m} (σ : Renaming m k) {left right},
    holds ρ left right → holds (σ ∘ ρ) (left.rename σ) (right.rename σ)
  reflect : ∀ {m} (ρ : Renaming n m) {left right},
    NeutralsAgree left right →
    holds ρ (.neutral (leftType.rename ρ) left)
      (.neutral (rightType.rename ρ) right)
  reify : ∀ {m} {ρ : Renaming n m} {left right},
    holds ρ left right →
    RelatedReadBack (leftType.rename ρ) (rightType.rename ρ) left right
  typesAgree : Conversion.TypesAgree leftType rightType
```

* `holds` is the relation itself.
* `reflect` says that two neutral values are related when they read back
  to equal normal forms. In particular a variable is related to itself.
* `reify` says that two related values can be read back, and that the
  two results are equal as normal forms.

The two go hand in hand at a function type. To read a function back,
read-back applies it to a fresh variable. The variable is related to
itself by `reflect` at the domain. So two related functions give related
results on it, and these can be read back by `reify` at the codomain.
This is the rule for a `lambda` of the
{ref "read-back"}[section on read-back], and it shows that `reify` holds
at the function type.

The fresh variable is the reason for the renamings in the definition. It
lives in a scope with one more name, as the
{ref "scopes"}[section on scopes] described. A relation that spoke about
one scope only would say nothing about a function at that variable. So
`holds` takes a renaming into a larger scope, and related functions take
related arguments to related results in every larger scope. The part
`rename` says that related values stay related when the scope grows.

Types are values as well, and the proof has to say which values are
types and which relation belongs to each. For `Nat` and for a function
type this goes by the form of the type. A universe is the hard case. The
elements of `U1` are types, among them `U0`. So the relation at `U1`
has to know the relation at `U0`.

The definition goes by recursion on the level: the relation at a
universe is built from the relations at the universes below it. This is
where the hierarchy of universes is used. A universe that is an element
of itself would leave nothing to recurse on.

With these relations, the statement that the induction carries can be
given. It is called the fundamental theorem of the relation. Take a
typing derivation for a term, and replace the variables of its context by
values, in two ways that are related at the types of the variables. Then
the term evaluates in both, and the two values are related at the type.

The proof goes by induction over the derivation. The case of an
application is now immediate, by the definition of the relation at a
function type. The replacement of variables is there for the case of a
`lambda`. Its body is typed with a variable, and it is evaluated later
with an argument in the place of that variable.

Normalization follows. In a well-formed context, each name can be
replaced by the value that the context holds for it. For a variable
without a value this is the neutral variable, which is related to itself
by `reflect`. For a definition it is the stored value, and the record
that is described below shows that it is related to itself. So the term
of a typed expression has a value that is related to itself, and by
`reify` the value can be read back. The type is treated in the same
way.

So far this is the argument that one finds in the literature. A large
part of the proof in the source is about a point that the argument takes
for granted.

The typing rules compare two types by reading them back, as rule Conv
does. The theorem above replaces variables by values, and it needs the
comparison to hold after the replacement too. When definitional equality
is given by rules on paper, it is stable under such a replacement by
construction. Here it is defined by read-back, for the particular values
at hand, and that it survives the replacement has to be proved.

To prove it, one has to know where each value came from. A closure
holds a body that was checked in the context of some `lambda`, and its
environment was filled later, somewhere else. The proof follows every
value back to the derivation that it came from. This is the purpose of
the relations that the
{ref "well-formed-contexts"}[section on contexts] deferred to this
chapter.

* `ValidType` records that a value is the value of a type expression,
  possibly of one that was written inside a closure.
* `Denotes` records the same for a value at a type.
* `Instantiates` records that the environment of a closure fits the
  context in which the body of the closure was checked.

This is the information that the assumption `context.WellFormed` gives
to the proof.

The theorem on normalization has two further parts: a normal form has
the type of the expression, and it is its own normal form. Both are
proved by induction over the read-back that produced the normal form.
Each rule of read-back writes a piece of syntax, and the typing rule for
that piece accepts it. A type is formed again at its level, a value
checks against its type, and a blocked computation synthesizes its type
again.

The proofs are in `Tartlet/Proofs`.

* `LogicalRelation.lean` and `Universes.lean` define the relations.
* `Reevaluation.lean` and `RelatedSubstitution.lean` define the
  replacement of variables by values.
* `Fundamental.lean` has the induction over the typing derivation.
* `VerifiedJudgments.lean` and the files on origins, on tracked
  contexts, and on comparisons that it builds on show that the
  comparisons are stable.
* `QuotationCorrectness.lean` has the two further parts.
* `ContextCorrectness.lean` states the results for well-formed contexts.
