# Piirakka book

This Verso manual imports the Piirakka repository through a local Lake
dependency on `..`. The book and the implementation both use Lean `v4.35.0`.

## Build and preview

From the repository root, run

```sh
cd book
lake exe piirakka-book --output _out
lake exe verso-serve _out/html-multi
```

The first build fetches dependencies pinned in `lake-manifest.json`. The
preview server prints its local address. To emit LaTeX as well, run
`lake exe piirakka-book --output _out --with-tex`. The TeX entry point is
`_out/tex/main.tex`.

## Write a chapter

Add the chapter under `PiirakkaBook/` and include it in `PiirakkaBook.lean`.
Use Verso's `lean` fences for checked Lean code and its dollar-sign/backtick
math syntax for inline and display LaTeX.
`PiirakkaBook/Formalization/Relations.lean` shows all three forms of content.

Import `PiirakkaBook.Examples` and `open PiirakkaBook` for Tartlet blocks.
Each block starts with an empty session and submits all its forms together. Use exactly one of
`(output := "...")` or `(error := "...")` in the opening fence. Output lines
are joined with `\n`. Use `output := ""` for a successful block that prints
nothing. Expected errors match the frontend's message, with positions
reported separately when an unexpected error occurs.

A block can save the session it reaches with `(name := arith)`, and a later
block can start from that session with `(after := arith)`. Only the later
block's own results are shown. Saved sessions carry over to chapters that
import the chapter defining them.

````verso
```tartlet (output := "1")
(the Nat (add1 zero))
```
````
