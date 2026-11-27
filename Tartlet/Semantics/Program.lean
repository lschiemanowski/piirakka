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
-- ANCHOR: NormalizesExpr
inductive NormalizesExpr : {n : Nat} →
    SemanticContext n → Expr n → Term n → Prop where
-- ANCHOR_END: NormalizesExpr
  /-- For `Γ ⊢ e ⇒ A` and `e ⇓ v`, a top-level expression produces
      `(readTerm_Γ(A, v) : readType_Γ(A))`. `synthesis` supplies the elaborated
      term and semantic type. The remaining premises evaluate the term and
      read back its type and value. See `eq-result`. -/
  -- ANCHOR: NormalizesExpr.annotated
  | annotated
      (synthesis : Synthesizes context expression term type)
      (evaluation : Evaluates context.values term value)
      (typeRead : ReadsType type typeTerm)
      (valueRead : ReadsTerm type value valueTerm) :
      NormalizesExpr context expression (.the typeTerm valueTerm)
  -- ANCHOR_END: NormalizesExpr.annotated

/-- A resolved form indexed by its input and output scope sizes. -/
-- ANCHOR: Form
inductive Form : Nat → Nat → Type where
-- ANCHOR_END: Form
  /-- A top-level expression uses the current scope. See `eq-syntax` and
      `programs-and-observable-results`. -/
  -- ANCHOR: Form.expression
  | expression (expression : Expr n) : Form n n
  -- ANCHOR_END: Form.expression
  /-- The body of `(define x t)` uses the preceding scope. Later forms
      have one additional slot for `x`. See `eq-syntax` and
      `programs-and-observable-results`. -/
  -- ANCHOR: Form.define
  | define (name : String) (body : Expr n) : Form n (n + 1)
  -- ANCHOR_END: Form.define

/-- A finite sequence of forms with matching scopes. -/
-- ANCHOR: Program
inductive Program : Nat → Nat → Type where
-- ANCHOR_END: Program
  /-- The empty sequence preserves the scope. See `eq-syntax`. -/
  -- ANCHOR: Program.nil
  | nil : Program n n
  -- ANCHOR_END: Program.nil
  /-- The rest of the sequence starts in the scope after the first form.
      See `eq-syntax` and `programs-and-observable-results`. -/
  -- ANCHOR: Program.cons
  | cons (form : Form n m) (rest : Program m k) : Program n k
  -- ANCHOR_END: Program.cons

namespace Program

/-- The top-level names and their corresponding semantic context. Names
    use the same slot indices as the type and value environments. -/
-- ANCHOR: State
structure State (n : Nat) where
  names : Fin n → String
  context : SemanticContext n
-- ANCHOR_END: State

/-- A well-formed program state has a well-formed semantic context and
    distinct top-level names. See `programs-and-observable-results`. -/
-- ANCHOR: State.WellFormed
def State.WellFormed (state : State n) : Prop :=
  state.context.WellFormed ∧ Function.Injective state.names
-- ANCHOR_END: State.WellFormed

def State.empty : State 0 := ⟨Fin.elim0, .empty⟩

/-- Add a transparent definition at slot `0` after the definition rule
    establishes the name's freshness and the body's type and value. -/
-- ANCHOR: State.define
def State.define (state : State n) (name : String)
    (type value : Value n) : State (n + 1) where
  names := Fin.cases name state.names
  context := state.context.define type value
-- ANCHOR_END: State.define

/-- An annotated result with the names of the scope in which it was produced. -/
-- ANCHOR: Output
structure Output where
  scope : Nat
  names : Fin scope → String
  term : Term scope
-- ANCHOR_END: Output

end Program

/-- Execute one form, giving its next state and any annotated result. -/
-- ANCHOR: Form.Executes
inductive Form.Executes : {n m : Nat} →
    Form n m → Program.State n → Program.State m →
    Option Program.Output → Prop where
-- ANCHOR_END: Form.Executes
  /-- A top-level expression emits its annotated normal form in its current
      scope and leaves the state unchanged. See `eq-result` and
      `programs-and-observable-results`. -/
  -- ANCHOR: Form.Executes.expression
  | expression (normalization : NormalizesExpr state.context expr normal) :
      Executes (.expression expr) state state (some ⟨_, state.names, normal⟩)
  -- ANCHOR_END: Form.Executes.expression
  /-- For `(define x t)`, `x` is fresh in the top-level names. Synthesize
      the type of `t`, evaluate its elaboration in the preceding state, and
      extend that state with the type and value. A definition emits no
      expression result. See `programs-and-observable-results`. -/
  -- ANCHOR: Form.Executes.define
  | define
      (fresh : ∀ slot : Fin n, name ≠ state.names slot)
      (synthesis : Synthesizes state.context body term type)
      (evaluation : Evaluates state.context.values term value) :
      Executes (.define name body) state (state.define name type value) none
  -- ANCHOR_END: Form.Executes.define

/-- Execute a batch left to right and collect its expression results in order. -/
-- ANCHOR: Program.Runs
inductive Program.Runs :
    {n m : Nat} → Program n m → State n → State m → List Output → Prop where
-- ANCHOR_END: Program.Runs
  /-- An empty batch leaves the state in place and emits no results.
      See `programs-and-observable-results`. -/
  -- ANCHOR: Program.Runs.nil
  | nil : Runs .nil state state []
  -- ANCHOR_END: Program.Runs.nil
  /-- Execute the leading form and run the rest from the resulting state.
      Its optional result precedes the results from the rest. See
      `programs-and-observable-results`. -/
  -- ANCHOR: Program.Runs.cons
  | cons
      (first : Form.Executes form initial next result)
      (rest : Runs remaining next final results) :
      Runs (.cons form remaining) initial final (result.toList ++ results)
  -- ANCHOR_END: Program.Runs.cons

/-- A source submission at the reader and name resolver boundary. -/
-- ANCHOR: Submission
inductive Submission (n : Nat) where
-- ANCHOR_END: Submission
  /-- Reading or resolving the source failed. See `reader-conventions` and
      `programs-and-observable-results`. -/
  -- ANCHOR: Submission.invalidSource
  | invalidSource
  -- ANCHOR_END: Submission.invalidSource
  /-- Reading and resolution supplied an entire scoped batch. See
      `programs-and-observable-results`. -/
  -- ANCHOR: Submission.forms
  | forms (program : Program n m)
  -- ANCHOR_END: Submission.forms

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
-- ANCHOR: Completes
inductive Completes : {n m : Nat} →
    Submission n → Program.State n → Program.State m →
    List Program.Output → Status → Prop where
-- ANCHOR_END: Completes
  /-- A complete run commits its final state and all of its results in one
      outcome. See `programs-and-observable-results`. -/
  -- ANCHOR: Completes.commit
  | commit (run : Program.Runs program initial final results) :
      Completes (.forms program) initial final results .committed
  -- ANCHOR_END: Completes.commit
  /-- If reading or resolution fails, the state is retained and the list
      of published results is empty. See `programs-and-observable-results`. -/
  -- ANCHOR: Completes.rejectSource
  | rejectSource : Completes .invalidSource initial initial [] .rejected
  -- ANCHOR_END: Completes.rejectSource
  /-- If the batch has no complete run, retain the original state and
      publish no results. This covers typing, evaluation, or read-back
      failure after any number of successful forms. See
      `programs-and-observable-results`. -/
  -- ANCHOR: Completes.rejectBatch
  | rejectBatch
      (failed :
        ¬ ∃ final results, Program.Runs program initial final results) :
      Completes (.forms program) initial initial [] .rejected
  -- ANCHOR_END: Completes.rejectBatch

end Submission

end Tartlet.Semantics
