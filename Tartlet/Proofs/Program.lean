import Tartlet.Semantics.Program

namespace Tartlet.Semantics

theorem Program.State.emptyWellFormed : Program.State.empty.WellFormed :=
  ⟨.empty, fun {slot} => Fin.elim0 slot⟩

private theorem definitionNamesInjective {state : Program.State n} {name : String}
    {type value : Value n} (distinct : Function.Injective state.names)
    (fresh : ∀ slot, name ≠ state.names slot) :
    Function.Injective (state.define name type value).names := by
  intro left right
  refine Fin.cases ?_ ?_ left
  · refine Fin.cases ?_ ?_ right
    · intro _
      rfl
    · intro slot equal
      exact (fresh slot (by simpa [Program.State.define] using equal)).elim
  · intro leftSlot
    refine Fin.cases ?_ ?_ right
    · intro equal
      exact (fresh leftSlot (by simpa [Program.State.define] using equal.symm)).elim
    · intro rightSlot equal
      exact congrArg Fin.succ (distinct (by simpa [Program.State.define] using equal))

/-- A successful form preserves typing of the context and uniqueness of names. -/
theorem Form.Executes.preservesWellFormed {form : Form n m}
    {initial : Program.State n} {final : Program.State m} {output : Option Program.Output}
    (ran : form.Executes initial final output) (wf : initial.WellFormed) : final.WellFormed := by
  cases ran with
  | expression _ => exact wf
  | define fresh synthesis evaluation =>
    exact ⟨.define wf.1 synthesis evaluation, definitionNamesInjective wf.2 fresh⟩

theorem Program.Runs.preservesWellFormed {program : Program n m}
    {initial : Program.State n} {final : Program.State m} {results : List Program.Output}
    (ran : program.Runs initial final results) (wf : initial.WellFormed) : final.WellFormed := by
  induction ran with
  | nil => exact wf
  | cons first _ restPreserves => exact restPreserves (first.preservesWellFormed wf)

theorem Submission.Completes.preservesWellFormed {submission : Submission n}
    {initial : Program.State n} {final : Program.State m}
    {results : List Program.Output} {status : Submission.Status}
    (completed : submission.Completes initial final results status)
    (wf : initial.WellFormed) : final.WellFormed := by
  cases completed with
  | commit run => exact run.preservesWellFormed wf
  | rejectSource | rejectBatch _ => exact wf

end Tartlet.Semantics
