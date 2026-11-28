import Tartlet.Proofs.ContextTermination
import Tartlet.Proofs.Program
import Tartlet.Proofs.Statements

/-!
# Correctness of the program runner

`runProgram` executes the forms of a batch with the verified core
operations. Its successful results are the runs of `Program.Runs`, and it
reports an error exactly when there is no run. From a well-formed state
the core operations always return, so the error is never an unfinished
computation.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics Tartlet.Implementation

theorem finish_ok {computation : Computation α} {value : α} :
    finish computation = .ok value ↔ computation.Returns value := by
  unfold finish Computation.Returns
  cases computation.run with
  | none => simp
  | some result => cases result <;> simp

theorem finish_finished {computation : Computation α} (finished : computation.Finishes) :
    finish computation ≠ .error .unfinished := by
  obtain ⟨result, run⟩ := finished
  unfold finish
  rw [run]
  cases result <;> simp

private theorem fresh_iff {state : Program.State n} {name : String} :
    (List.finRange n).any (fun slot => state.names slot == name) = false ↔
      ∀ slot : Fin n, name ≠ state.names slot := by
  simp only [List.any_eq_false, List.mem_finRange, beq_iff_eq, forall_const]
  exact ⟨fun distinct slot equal => distinct slot equal.symm,
    fun distinct slot equal => distinct slot equal.symm⟩

theorem executeForm_complete {form : Form n m} {state : Program.State n}
    {next : Program.State m} {output : Option Program.Output}
    (executed : form.Executes state next output) :
    executeForm state form = .ok (next, output) := by
  cases executed with
  | expression normalization =>
    simp [executeForm, finish_ok.mpr (normalize_complete normalization), bind, Except.bind, pure,
      Except.pure]
  | define fresh synthesis evaluation =>
    simp [executeForm, fresh_iff.mpr fresh, finish_ok.mpr (synth_complete synthesis),
      finish_ok.mpr (eval_complete evaluation), bind, Except.bind, pure, Except.pure]

theorem executeForm_sound {form : Form n m} {state : Program.State n}
    {next : Program.State m} {output : Option Program.Output}
    (run : executeForm state form = .ok (next, output)) :
    form.Executes state next output := by
  cases form with
  | expression expression =>
    unfold executeForm at run
    cases normalized : finish (normalize state.context expression) with
    | error failure => simp [normalized, bind, Except.bind] at run
    | ok term =>
      simp only [normalized, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at run
      obtain ⟨rfl, rfl⟩ := run
      exact .expression (normalize_sound (finish_ok.mp normalized))
  | define name body =>
    unfold executeForm at run
    cases duplicate : (List.finRange _).any (fun slot => state.names slot == name) with
    | true => simp [duplicate, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at run
    | false =>
      cases synthesized : finish (synth state.context body) with
      | error failure => simp [duplicate, synthesized, bind, Except.bind] at run
      | ok result =>
        cases evaluated : finish (eval state.context.values result.term) with
        | error failure =>
          simp [duplicate, synthesized, evaluated, bind, Except.bind] at run
        | ok value =>
          simp only [duplicate, synthesized, evaluated, bind, Except.bind, pure, Except.pure,
            Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at run
          obtain ⟨rfl, rfl⟩ := run
          exact .define (fresh_iff.mp duplicate) (synth_sound (finish_ok.mp synthesized))
            (eval_sound (finish_ok.mp evaluated))

/-- In a well-formed state, a failing form is rejected or defines a name
    twice. Its core computations all return. -/
theorem executeForm_finished {form : Form n m} {state : Program.State n}
    {failure : ProgramFailure} (wellFormed : state.WellFormed)
    (run : executeForm state form = .error failure) : failure ≠ .unfinished := by
  cases form with
  | expression expression =>
    unfold executeForm at run
    cases normalized : finish (normalize state.context expression) with
    | ok term => simp [normalized, bind, Except.bind, pure, Except.pure] at run
    | error reason =>
      simp only [normalized, bind, Except.bind, Except.error.injEq] at run
      subst run
      intro unfinished
      exact finish_finished (normalizerFinishes wellFormed.1 expression) (unfinished ▸ normalized)
  | define name body =>
    unfold executeForm at run
    cases duplicate : (List.finRange _).any (fun slot => state.names slot == name) with
    | true =>
      simp only [duplicate, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
        ↓reduceIte, Except.error.injEq] at run
      subst run
      simp
    | false =>
      cases synthesized : finish (synth state.context body) with
      | error reason =>
        simp only [duplicate, synthesized, bind, Except.bind, Bool.false_eq_true,
          ↓reduceIte, Except.error.injEq] at run
        subst run
        intro unfinished
        exact finish_finished (checkerTermination.synthesis body wellFormed.1)
          (unfinished ▸ synthesized)
      | ok result =>
        have returned := finish_ok.mp synthesized
        cases evaluated : finish (eval state.context.values result.term) with
        | ok value =>
          simp [duplicate, synthesized, evaluated, bind, Except.bind, pure, Except.pure] at run
        | error reason =>
          simp only [duplicate, synthesized, evaluated, bind, Except.bind,
            Bool.false_eq_true, ↓reduceIte, Except.error.injEq] at run
          subst run
          intro unfinished
          obtain ⟨output, normalized⟩ := normalizationTotal wellFormed.1 (synth_sound returned)
          unfold normalize at normalized
          rw [Computation.bind_of_returns returned] at normalized
          simp only [Computation.bind_returns] at normalized
          obtain ⟨value, evaluates, _⟩ := normalized
          exact finish_finished ⟨.ok value, evaluates⟩ (unfinished ▸ evaluated)

private theorem toList_reverse (output : Option α) : output.toList.reverse = output.toList := by
  cases output <;> rfl

/-- The loop of the runner returns the outputs collected so far, followed
    by the results of a run of the remaining forms. -/
theorem runProgram_run_ok {program : Program n m} {state : Program.State n}
    {final : Program.State m} {formNumber : Nat} {collected outputs : List Program.Output} :
    runProgram.run state program formNumber collected = .ok (final, outputs) ↔
      ∃ results, Program.Runs program state final results ∧
        outputs = collected.reverse ++ results := by
  induction program generalizing formNumber collected with
  | nil =>
    simp only [runProgram.run, Except.ok.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨[], .nil, by simp⟩
    · rintro ⟨results, run, rfl⟩
      cases run
      simp
  | cons form rest ih =>
    unfold runProgram.run
    constructor
    · intro run
      cases executed : executeForm state form with
      | error failure => simp [executed] at run
      | ok step =>
        obtain ⟨next, output⟩ := step
        simp only [executed] at run
        obtain ⟨results, runs, rfl⟩ := ih.mp run
        exact ⟨output.toList ++ results, .cons (executeForm_sound executed) runs,
          by simp [toList_reverse]⟩
    · rintro ⟨results, run, rfl⟩
      cases run with
      | cons first remaining =>
        simp only [executeForm_complete first]
        exact ih.mpr ⟨_, remaining, by simp [toList_reverse]⟩

theorem runProgram_ok {program : Program n m} {initial : Program.State n}
    {final : Program.State m} {outputs : List Program.Output} :
    runProgram initial program = .ok (final, outputs) ↔
      Program.Runs program initial final outputs := by
  unfold runProgram
  rw [runProgram_run_ok]
  constructor
  · rintro ⟨results, run, rfl⟩
    simpa using run
  · intro run
    exact ⟨outputs, run, by simp⟩

theorem runProgram_error {program : Program n m} {initial : Program.State n} :
    (∃ error, runProgram initial program = .error error) ↔
      ¬ ∃ final outputs, Program.Runs program initial final outputs := by
  constructor
  · rintro ⟨error, failed⟩ ⟨final, outputs, run⟩
    rw [runProgram_ok.mpr run] at failed
    cases failed
  · intro noRun
    cases outcome : runProgram initial program with
    | error error => exact ⟨error, rfl⟩
    | ok result =>
      obtain ⟨final, outputs⟩ := result
      exact (noRun ⟨final, outputs, runProgram_ok.mp outcome⟩).elim

private theorem runProgram_run_finished {program : Program n m} {state : Program.State n}
    {formNumber : Nat} {collected : List Program.Output} {error : ProgramError}
    (wellFormed : state.WellFormed)
    (run : runProgram.run state program formNumber collected = .error error) :
    error.failure ≠ .unfinished := by
  induction program generalizing formNumber collected with
  | nil => simp [runProgram.run] at run
  | cons form rest ih =>
    unfold runProgram.run at run
    cases executed : executeForm state form with
    | error failure =>
      simp only [executed, Except.error.injEq] at run
      subst run
      exact executeForm_finished wellFormed executed
    | ok step =>
      obtain ⟨next, output⟩ := step
      simp only [executed] at run
      exact ih ((executeForm_sound executed).preservesWellFormed wellFormed) run

theorem runnerCorrect : RunnerCorrect where
  specification := runProgram_ok
  rejection := runProgram_error
  finishes := fun wellFormed run => runProgram_run_finished wellFormed run

/-- The runner decides the outcome of a submission: it commits the final
    state and the results of a run, or it rejects the batch and keeps the
    state. -/
theorem runProgram_completes (initial : Program.State n) (program : Program n m) :
    match runProgram initial program with
    | .ok (final, outputs) =>
      Submission.Completes (.forms program) initial final outputs .committed
    | .error _ => Submission.Completes (.forms program) initial initial [] .rejected := by
  cases outcome : runProgram initial program with
  | ok result =>
    obtain ⟨final, outputs⟩ := result
    exact .commit (runProgram_ok.mp outcome)
  | error error => exact .rejectBatch (runProgram_error.mp ⟨error, outcome⟩)

end Tartlet.Proofs
