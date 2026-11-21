import Tartlet.Proofs.Correctness
import Tartlet.Proofs.Program
import Tartlet.Proofs.Typing

namespace Tartlet.Semantics

mutual
  /-- A value is closed if it contains no neutral, including in its captured
      environments. This can hold in an ambient scope of any size. -/
  def Value.Closed (value : Value n) : Prop :=
    match value with
    | .pi domain codomain | .sigma domain codomain => domain.Closed ∧ codomain.Closed
    | .lam body => body.Closed
    | .pair first second => first.Closed ∧ second.Closed
    | .add1 predecessor => predecessor.Closed
    | .eq carrier left right => carrier.Closed ∧ left.Closed ∧ right.Closed
    | .neutral .. => False
    | _ => True

  def Closure.Closed (closure : Closure n) : Prop :=
    match closure with
    | .syntax env _ => env.Closed

  def Environment.Closed (env : Environment n m) : Prop :=
    match env with
    | .empty => True
    | .extend prior value => prior.Closed ∧ value.Closed
end

theorem Environment.lookup_closed {env : Environment n m} (closed : env.Closed) (index : Fin m) :
    (env.lookup index).Closed := by
  cases env with
  | empty => exact Fin.elim0 index
  | extend prior _ =>
    refine Fin.cases closed.2 (fun slot => Environment.lookup_closed (env := prior) closed.1 slot) index
termination_by structural env

mutual
  theorem Value.Closed.rename {ρ : Renaming n k} {value : Value n}
      (closed : value.Closed) : (value.rename ρ).Closed := by
    cases value with
    | pi domain codomain | sigma domain codomain =>
      exact ⟨Value.Closed.rename (value := domain) closed.1,
        Closure.Closed.rename (closure := codomain) closed.2⟩
    | lam body => exact Closure.Closed.rename (closure := body) closed
    | pair first second =>
      exact ⟨Value.Closed.rename (value := first) closed.1, Value.Closed.rename (value := second) closed.2⟩
    | add1 predecessor => exact Value.Closed.rename (value := predecessor) closed
    | eq carrier left right =>
      exact ⟨Value.Closed.rename (value := carrier) closed.1, Value.Closed.rename (value := left) closed.2.1,
        Value.Closed.rename (value := right) closed.2.2⟩
    | neutral => exact closed
    | _ => trivial
  termination_by structural value

  theorem Closure.Closed.rename {ρ : Renaming n k} {closure : Closure n}
      (closed : closure.Closed) : (closure.rename ρ).Closed := by
    cases closure with
    | «syntax» env _ => exact Environment.Closed.rename (env := env) closed
  termination_by structural closure

  theorem Environment.Closed.rename {ρ : Renaming n k} {env : Environment n m}
      (closed : env.Closed) : (env.rename ρ).Closed := by
    cases env with
    | empty => trivial
    | extend prior value =>
      exact ⟨Environment.Closed.rename (env := prior) closed.1, Value.Closed.rename (value := value) closed.2⟩
  termination_by structural env
end

theorem ProjectsFirst.closed {pair : Value n} (projection : ProjectsFirst pair value) (closed : pair.Closed) :
    value.Closed := by
  cases projection with
  | pair => exact closed.1
  | neutral => exact closed.elim

/-- Evaluation in a closed environment creates no neutral. The companion
    motives carry closedness through the operations called by evaluation. -/
theorem Evaluates.closed (evaluation : Evaluates env term value) (closed : env.Closed) :
    value.Closed := by
  revert closed
  refine Evaluates.rec
    (motive_1 := fun env _ value _ => env.Closed → value.Closed)
    (motive_2 := fun function argument value _ => function.Closed → argument.Closed → value.Closed)
    (motive_3 := fun pair value _ => pair.Closed → value.Closed)
    (motive_4 := fun proof motive base _ value _ => proof.Closed → motive.Closed → base.Closed → value.Closed)
    (motive_5 := fun target motive base step _ value _ =>
      target.Closed → motive.Closed → base.Closed → step.Closed → value.Closed)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ evaluation
  all_goals
    intros
    try simp only [Value.Closed, Closure.Closed, Environment.Closed] at *
  all_goals
    first
    | trivial
    | exact Environment.lookup_closed (by assumption) _
    | grind [ProjectsFirst.closed]

theorem Program.Runs.closedEnvironment (run : Runs program initial final outputs)
    (closed : initial.context.values.Closed) : final.context.values.Closed := by
  induction run with
  | nil => exact closed
  | cons step _ ih =>
    apply ih
    cases step with
    | expression => exact closed
    | define _ _ evaluation => exact ⟨closed.rename, (evaluation.closed closed).rename⟩

end Tartlet.Semantics

namespace Tartlet.Proofs

open Tartlet.Semantics Tartlet.Implementation

/-- Normalization in reachable states entails consistency after a sequence of
    transparent definitions. A definition evaluates in a closed environment,
    so reaching a session with definitions does not supply neutral values. -/
theorem sessionConsistency_of_reachableNormalization
    (total : ∀ {n} {program : Program 0 n} {state : Program.State n} {outputs expression term type},
      Program.Runs program .empty state outputs → Synthesizes state.context expression term type →
      ∃ output, (normalize state.context expression).Returns output) : SessionConsistency := by
  intro n program state outputs run expression term checked
  have formed : FormsType state.context .absurd .absurd .absurd 0 := .type .absurd .absurd
  have annotated := Synthesizes.ann formed checked
  obtain ⟨_, normalized⟩ := total run annotated
  match normalize_sound normalized with
  | .annotated typed evaluated _ read =>
    obtain ⟨_, rfl⟩ := typed.deterministic annotated
    have closed := evaluated.closed (run.closedEnvironment trivial)
    cases read
    all_goals exact closed

theorem sessionConsistency_of_total (total : NormalizationTotal) : SessionConsistency :=
  sessionConsistency_of_reachableNormalization (fun run typing =>
    total (run.preservesWellFormed Program.State.emptyWellFormed).1 typing)

end Tartlet.Proofs
