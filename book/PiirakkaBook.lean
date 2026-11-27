import VersoManual
import PiirakkaBook.Language
import PiirakkaBook.Formalization
import PiirakkaBook.Add1
import PiirakkaBook.Frontend
import PiirakkaBook.Normalization
import PiirakkaBook.Verification
import PiirakkaBook.Sessions

open Verso.Genre Manual

#doc (Manual) "Piirakka: Implementing and Verifying Tartlet" =>

Piirakka is the Finnish word for pie. This book is about a small one:
Tartlet, a dependently typed language with Lisp syntax, and an implementation
of it in Lean that comes with proofs.

You may already know Tartlet's bigger sibling. Pie is the language of
_The Little Typer_ by Daniel P. Friedman and David Thrane Christiansen
(MIT Press, 2018), which teaches dependent types through a long series of
questions and answers. Tartlet is Pie cut down to a size that fits a
tutorial. Christiansen introduced it in
[_Checking Dependent Types with Normalization by Evaluation: A Tutorial_](https://davidchristiansen.dk/tutorials/nbe/),
where he builds a type checker and an evaluator for it step by step. If you
have worked through that tutorial, much of this book will look familiar.

We changed one thing. The tutorial's Tartlet has a single universe `U`. Ours
has a universe for every level, `U0`, `U1`, and so on, each an element of
the next. If you come from Pie, the
{ref "differences-from-pie"}[end of the first section] lists what else to
expect.

What Piirakka adds is the Lean side. The type checker and the normalizer are
Lean programs, the rules of the language are Lean definitions, and Lean
checks the proofs that connect the two. They say that the checker accepts
exactly what the rules allow, that it always comes back with an answer, that
normalization does what the rules describe, and that no closed program has
the empty type `Absurd`.

We start with the language itself, with examples you can run and no Lean in
sight. The chapters after that turn to the Lean code: how the rules are
formalized, what the theorems say, and how their proofs go.

{include 1 PiirakkaBook.Language}

{include 1 PiirakkaBook.Formalization}

{include 1 PiirakkaBook.Add1}

{include 1 PiirakkaBook.Frontend}

{include 1 PiirakkaBook.Normalization}

{include 1 PiirakkaBook.Verification}

{include 1 PiirakkaBook.Sessions}
