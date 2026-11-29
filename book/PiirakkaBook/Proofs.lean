import VersoManual
import PiirakkaBook.Proofs.Soundness
import PiirakkaBook.Proofs.Normalization
import PiirakkaBook.Proofs.Termination
import PiirakkaBook.Proofs.Consistency

open Verso.Genre Manual

#doc (Manual) "The gist of the proofs" =>
%%%
tag := "proofs"
%%%

The third chapter stated the theorems, and it asked you to take the
proofs from Lean. This chapter is for the reader who wants to know why
the theorems are true.

We do not go through the proofs. In the source they fill more than a
hundred files, and most of what is in them is bookkeeping. For each of
the main theorems we give the idea instead: what the induction is over,
what had to be invented, and where the difficulty lies. Each sketch is a
page or two. Lean code appears only where a statement says more than a
sentence would, and each section ends with the files in which the proof
is found.

The sections are in the order in which the proofs depend on each other.
This is not quite the order of the third chapter. Normalization comes
before termination here, because the proof that the checker finishes
uses it.

{include 1 PiirakkaBook.Proofs.Soundness}

{include 1 PiirakkaBook.Proofs.Normalization}

{include 1 PiirakkaBook.Proofs.Termination}

{include 1 PiirakkaBook.Proofs.Consistency}
