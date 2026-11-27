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

{include 1 PiirakkaBook.Formalization.Relations}

{include 1 PiirakkaBook.Formalization.Syntax}

{include 1 PiirakkaBook.Formalization.Values}

{include 1 PiirakkaBook.Formalization.Evaluation}

{include 1 PiirakkaBook.Formalization.Scopes}

{include 1 PiirakkaBook.Formalization.ReadBack}

{include 1 PiirakkaBook.Formalization.Typing}

{include 1 PiirakkaBook.Formalization.Contexts}

{include 1 PiirakkaBook.Formalization.Programs}
