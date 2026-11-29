# piirakka

[Pie](https://docs.racket-lang.org/pie/) is an educational dependently typed programming language, which is described in [The Little Typer](https://mitpress.mit.edu/9780262536431/the-little-typer/). Tartlet is a simplified dialect of Pie, which was introduced by David Thrane Christiansen in [this tutorial](https://davidchristiansen.dk/tutorials/nbe/), which explains how type checking can be implemented for a dependently typed language via normalization by evaluation.

Piirakka is an implementation of Tartlet in Lean. To allow a consistency proof, a universe hierarchy was introduced, which Tartlet lacks. Moreover, there is minor syntactic sugar: numerals like 3 are turned into the internal representation `(the Nat (add1 (add1 (add1 zero))))` and currying is facilitated by turning `(f a b)` into `((f a) b)`.

In contrast to David Thrane Christiansen's tutorial, the semantics of the language are first formalized by inductive predicates. The evaluator and type checker are then built according to these semantics.

The repo also contains proofs of the following facts:
- every result of the evaluator, the type checker, and the normalizer conforms to the formalized semantics of the language (soundness)
- every result that the semantics allow is returned by the implementation (completeness)
- the type checker finishes on every expression in finitely many steps
- every expression with a type has a normal form
- the language is consistent: there is no proof of false, which is equivalent to saying that the type Absurd is not inhabited by a closed expression.

Aside from the Lean code, there is [Verso documentation](https://lschiemanowski.github.io/piirakka/), which explains:
1. [The language semantics](https://lschiemanowski.github.io/piirakka/The-Tartlet-language/)
2. [The formalization of the semantics](https://lschiemanowski.github.io/piirakka/The-formalized-semantics/)
3. [The theorems above](https://lschiemanowski.github.io/piirakka/The-interpreter-and-its-theorems/)
4. [The proof ideas](https://lschiemanowski.github.io/piirakka/The-gist-of-the-proofs/)

The code has been written (mostly) by GPT-6.2 Sol, while the documentation has been written by Claude Fable 5.2. I am happy with chapters 1 and 2, while I will probably revisit chapters 3 and 4.

The main purpose of this project was for me to learn how a dependently typed language is implemented and how its properties can be proven.


To run the REPL from the repository root, run
```
lake exe tartlet
```
To serve the Verso documentation locally, run
```
cd book
lake exe piirakka-book --output _out
lake exe verso-serve _out/html-multi
```
The second command builds the book and checks every example in it. The third serves it at http://localhost:8000.
