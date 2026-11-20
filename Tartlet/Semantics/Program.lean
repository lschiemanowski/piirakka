import Tartlet.Semantics.ContextWellFormed

/-!
# Programs and submissions

A program is a sequence of scoped forms. Each form's input scope is the
preceding form's output scope. The reader and name resolver supply these
forms from source, with identifier names and resolved variable indices.
`Form.Executes` gives one form's effect, and `Program.Runs` relates an
entire batch to its final state and buffered results.

`Submission.Completes` gives the observable transaction. A successful run
publishes all its results and commits its final state together. A rejected
submission has the original state and an empty list of results.

Spec references use the labels in `docs/language-spec.tex`,
relative to the project root.
-/

namespace Tartlet.Semantics

/-- `NormalizesExpr Γ e t` reads back a synthesizing expression as an
    annotated normal form with its synthesized type. -/
inductive NormalizesExpr : {n : Nat} → SemanticContext n → Expr n → Term n → Prop where
  /-- For `Γ ⊢ e ⇒ A` and `e ⇓ v`, a top-level expression produces
      `(readTerm_Γ(A, v) : readType_Γ(A))`. `synthesis` supplies the elaborated
      term and semantic type. The remaining premises evaluate the term and
      read back its type and value. See `eq-result`. -/
  | annotated
      (synthesis : Synthesizes context expression term type)
      (evaluation : Evaluates context.values term value)
      (typeRead : ReadsType type typeTerm)
      (valueRead : ReadsTerm type value valueTerm) :
      NormalizesExpr context expression (.the typeTerm valueTerm)

/-- A resolved form indexed by its input and output scope sizes. -/
inductive Form : Nat → Nat → Type where
  /-- A top-level expression uses the current scope. See `eq-syntax` and
      `programs-and-observable-results`. -/
  | expression (expression : Expr n) : Form n n
  /-- The body of `(define x t)` uses the preceding scope. Later forms
      have one additional slot for `x`. See `eq-syntax` and
      `programs-and-observable-results`. -/
  | define (name : String) (body : Expr n) : Form n (n + 1)

/-- A finite sequence of forms with matching scopes. -/
inductive Program : Nat → Nat → Type where
  /-- The empty sequence preserves the scope. See `eq-syntax`. -/
  | nil : Program n n
  /-- The rest of the sequence starts in the scope after the first form.
      See `eq-syntax` and `programs-and-observable-results`. -/
  | cons (form : Form n m) (rest : Program m k) : Program n k

namespace Program

/-- The top-level names and their corresponding semantic context. Names
    use the same slot indices as the type and value environments. -/
structure State (n : Nat) where
  names : Fin n → String
  context : SemanticContext n

/-- A well-formed program state has a well-formed semantic context and
    distinct top-level names. See `programs-and-observable-results`. -/
def State.WellFormed (state : State n) : Prop :=
  state.context.WellFormed ∧ Function.Injective state.names

def State.empty : State 0 := ⟨Fin.elim0, .empty⟩

/-- Add a transparent definition at slot `0` after the definition rule
    establishes the name's freshness and the body's type and value. -/
def State.define (state : State n) (name : String) (type value : Value n) : State (n + 1) where
  names := Fin.cases name state.names
  context := state.context.define type value

/-- An annotated result with the names of the scope in which it was produced. -/
structure Output where
  scope : Nat
  names : Fin scope → String
  term : Term scope

end Program

/-- Execute one form, giving its next state and any annotated result. -/
inductive Form.Executes :
    {n m : Nat} → Form n m → Program.State n → Program.State m → Option Program.Output → Prop where
  /-- A top-level expression emits its annotated normal form in its current
      scope and leaves the state unchanged. See `eq-result` and
      `programs-and-observable-results`. -/
  | expression (normalization : NormalizesExpr state.context expr normal) :
      Executes (.expression expr) state state (some ⟨_, state.names, normal⟩)
  /-- For `(define x t)`, `x` is fresh in the top-level names. Synthesize
      the type of `t`, evaluate its elaboration in the preceding state, and
      extend that state with the type and value. A definition emits no
      expression result. See `programs-and-observable-results`. -/
  | define
      (fresh : ∀ slot : Fin n, name ≠ state.names slot)
      (synthesis : Synthesizes state.context body term type)
      (evaluation : Evaluates state.context.values term value) :
      Executes (.define name body) state (state.define name type value) none

/-- Execute a batch left to right and collect its expression results in order. -/
inductive Program.Runs :
    {n m : Nat} → Program n m → State n → State m → List Output → Prop where
  /-- An empty batch leaves the state in place and emits no results.
      See `programs-and-observable-results`. -/
  | nil : Runs .nil state state []
  /-- Execute the leading form and run the rest from the resulting state.
      Its optional result precedes the results from the rest. See
      `programs-and-observable-results`. -/
  | cons
      (first : Form.Executes form initial next result)
      (rest : Runs remaining next final results) :
      Runs (.cons form remaining) initial final (result.toList ++ results)

/-- A source submission at the reader and name resolver boundary. -/
inductive Submission (n : Nat) where
  /-- Reading or resolving the source failed. See `reader-conventions` and
      `programs-and-observable-results`. -/
  | invalidSource
  /-- Reading and resolution supplied an entire scoped batch. See
      `programs-and-observable-results`. -/
  | forms (program : Program n m)

namespace Submission

/-- The observable status of a submission. -/
inductive Status where
  /-- The batch's final state and results are committed together.
      See `programs-and-observable-results`. -/
  | committed
  /-- The starting state is retained and no results are published.
      See `programs-and-observable-results`. -/
  | rejected

/-- Relate a submission to its status, resulting state, and published results. -/
inductive Completes :
    {n m : Nat} → Submission n → Program.State n → Program.State m → List Program.Output → Status → Prop where
  /-- A complete run commits its final state and all of its results in one
      outcome. See `programs-and-observable-results`. -/
  | commit (run : Program.Runs program initial final results) :
      Completes (.forms program) initial final results .committed
  /-- If reading or resolution fails, the state is retained and the list
      of published results is empty. See `programs-and-observable-results`. -/
  | rejectSource : Completes .invalidSource initial initial [] .rejected
  /-- If the batch has no complete run, retain the original state and
      publish no results. This covers typing, evaluation, or read-back
      failure after any number of successful forms. See
      `programs-and-observable-results`. -/
  | rejectBatch (failed : ¬ ∃ final results, Program.Runs program initial final results) :
      Completes (.forms program) initial initial [] .rejected

end Submission

end Tartlet.Semantics
