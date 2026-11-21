import VersoManual
import PiirakkaBook.Add1
import PiirakkaBook.Frontend
import PiirakkaBook.Normalization
import PiirakkaBook.Verification
import PiirakkaBook.Sessions

open Verso.Genre Manual

#doc (Manual) "Piirakka: Implementing and Verifying Tartlet" =>

Tartlet is a small dependently typed language with S-expression syntax.
Piirakka implements it in Lean, including the type checker, the normalizer, and
proofs about their behavior. This book follows a Tartlet program through those
layers. It uses Tartlet for runnable examples, mathematical notation for the
rules, and Lean for the implementation and its verification.

{include 1 PiirakkaBook.Add1}

{include 1 PiirakkaBook.Frontend}

{include 1 PiirakkaBook.Normalization}

{include 1 PiirakkaBook.Verification}

{include 1 PiirakkaBook.Sessions}
