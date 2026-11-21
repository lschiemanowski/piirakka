# piirakka

A Lean implementation of Tartlet, a dependently typed dialect of Pie.

Start the REPL from a terminal with `lake exe tartlet`. Definitions
persist across submissions. The `... ` prompt means the reader is waiting
for more input. Type `:quit` or send EOF to exit. Use
`lake exe tartlet --repl` to drive the same loop from a pipe.

At the prompt, `:load examples/division-by-two.tartlet` runs the whole file
as one submission. Its definitions are available at the next prompt if
the load succeeds. Enter paths relative to the working directory or use
an absolute path. Spaces within a path are accepted as typed.

Run a file with `lake exe tartlet example.tartlet`, or pipe a batch into
`lake exe tartlet`. Each complete REPL submission, file, or stdin batch
commits its definitions and results together. Multiple files share a
session.

```sh
printf '(define one 1)\none\n' | lake exe tartlet
# 1
```

`lake build` builds the CLI and checks the core proofs. `lake test` runs
the [language spec](docs/language-spec.md) examples through the frontend
and checks round trips, session rollback, and both CLI modes.
