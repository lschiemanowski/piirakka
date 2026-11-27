import VersoManual
import PiirakkaBook.Formalization.Relations
import PiirakkaBook.Formalization.Syntax
import PiirakkaBook.Formalization.Values
import PiirakkaBook.Formalization.Evaluation
import PiirakkaBook.Formalization.Scopes
import PiirakkaBook.Formalization.ReadBack
import PiirakkaBook.Formalization.Typing
import PiirakkaBook.Formalization.Contexts
import PiirakkaBook.Formalization.Programs
import PiirakkaBook.Diagrams

open Verso.Genre Manual

#doc (Manual) "The formalized semantics" =>
%%%
tag := "formalization"
%%%

The first chapter described Tartlet with rules on paper. This chapter shows
the same rules as Lean definitions. You will need to read some Lean to
follow it, and we explain the constructions as they come up: what an
inductive relation is, how a constructor states a rule, and how the
definitions fit together.

Nothing is proved here. The definitions say what it means for an
expression to evaluate, to be read back, and to have a type. The programs
that compute these things, and the theorems about them, come in the
chapters after this one.

The following picture shows what happens to one expression on its way
through the interpreter, and which section treats each step. The example
is the application `(identity zero)`, in a session that has defined
`identity` as the identity function on `Nat`. The sections come back to
it several times.

```diagram (cssWidth := "38em")
PiirakkaBook.Diagrams.expressionLife
```

The boxes are the forms that the expression takes. Each is a data type of
this chapter. The arrows are the steps from one form to the next. The two
dashed arrows belong to the frontend of the interpreter, which reads the
text and prints the result, and which this chapter does not cover. The
three solid arrows are relations. Synthesis turns the expression into a
term and finds its type. Evaluation turns the term into a value. Read-back
turns the value into a term again, the normal form. The relation
`NormalizesExpr` of the last section puts the three together.

The sections follow this path, with three stops on the way. The values
that evaluation produces come before evaluation. The section on scopes
prepares read-back, which has to go under binders. The section on
well-formed contexts says which contexts the typing rules are meant for.

{include 1 PiirakkaBook.Formalization.Relations}

{include 1 PiirakkaBook.Formalization.Syntax}

{include 1 PiirakkaBook.Formalization.Values}

{include 1 PiirakkaBook.Formalization.Evaluation}

{include 1 PiirakkaBook.Formalization.Scopes}

{include 1 PiirakkaBook.Formalization.ReadBack}

{include 1 PiirakkaBook.Formalization.Typing}

{include 1 PiirakkaBook.Formalization.Contexts}

{include 1 PiirakkaBook.Formalization.Programs}
