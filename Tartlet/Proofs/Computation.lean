import Tartlet.Implementation.Evaluation

namespace Tartlet.Implementation.Computation

@[simp] theorem pure_returns {input output : α} :
    (pure input : Computation α).Returns output ↔ input = output := by
  change some (Except.ok input : Except Rejection α) = some (.ok output) ↔ _
  simp

@[simp] theorem throw_returns {error : Rejection} {value : α} :
    ¬ (throw error : Computation α).Returns value := by
  change some (Except.error error : Except Rejection α) ≠ some (.ok value)
  simp

@[simp] theorem bind_returns {computation : Computation α} {next : α → Computation β} {value : β} :
    (computation >>= next).Returns value ↔
      ∃ input, computation.Returns input ∧ (next input).Returns value := by
  change (computation.run.bind (ExceptT.bindCont next) = some (.ok value)) ↔ _
  cases run : computation.run with
  | none => simp [Returns, run]
  | some out => cases out <;> simp [Returns, run, ExceptT.bindCont] <;> rfl

theorem bind_of_returns {computation : Computation α} {next : α → Computation β}
    {value : α} (returns : computation.Returns value) :
    computation >>= next = next value := by
  unfold Returns at returns
  change computation.run.bind (ExceptT.bindCont next) = (next value).run
  rw [returns]
  rfl

theorem admissible_returns (value : α) (P : Prop) :
    Lean.Order.admissible (fun computation : Computation α => computation.Returns value → P) :=
  Lean.Order.Option.admissible_eq_some P (Except.ok (ε := Rejection) value)

end Tartlet.Implementation.Computation
