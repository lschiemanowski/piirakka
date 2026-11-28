import Tartlet.Proofs.Correctness

/-!
# Self-application has no outcome

Support for the book's section on termination. The evaluator has no
outcome on the application of `(lambda (x) (x x))` to itself. The proof
is by fixed-point induction on the definition of `eval`.
-/

namespace PiirakkaBook

open Tartlet.Semantics Tartlet.Implementation
open Lean.Order

/-- The value of `(lambda (x) (x x))` in the environment `env`. -/
def selfClosure (env : Environment n k) : Value n :=
  .lam (.syntax env (.app (.var 0) (.var 0)))

private theorem admissible_run {α : Type} (result : Except Rejection α) (P : Prop) :
    admissible (fun computation : Computation α => computation.run = some result → P) :=
  Lean.Order.Option.admissible_eq_some P result

/-- What an outcome of evaluating `term` in `environment` can be when the
    environment ends in a `selfClosure`: none for `(x x)`, and the closure
    for `x`. -/
private def Allowed {n m : Nat} (environment : Environment n m) (term : Term m)
    (result : Except Rejection (Value n)) : Prop :=
  ∀ k (env : Environment n k) (scope : m = k + 1),
    environment = scope ▸ env.extend (selfClosure env) →
    (term ≠ scope ▸ .app (.var 0) (.var 0)) ∧
    (term = scope ▸ .var 0 → result = .ok (selfClosure env))

private theorem selfClosure_noResult {n : Nat} :
    ∀ k (env : Environment n k) result,
      (applyValue (selfClosure env) (selfClosure env)).run ≠ some result := by
  have key := eval.mutual_fixpoint_induct (n := n)
    (fun eval => ∀ {m} (environment : Environment n m) term result,
      (eval environment term).run = some result → Allowed environment term result)
    (fun _ => True)
    (fun applyValue => ∀ function argument result,
      (applyValue function argument).run = some result →
        ∀ k (env : Environment n k), function = selfClosure env → argument ≠ selfClosure env)
    (fun _ => True)
    (fun _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro k env result run
    exact key.2.2.1 _ _ _ run k env rfl rfl
  · exact admissible_pi_apply _ fun _ => admissible_pi_apply _ fun _ =>
      admissible_pi_apply _ fun _ => admissible_pi _ fun _ => admissible_run _ _
  · exact fun _ _ _ => trivial
  · exact admissible_pi_apply _ fun _ => admissible_pi_apply _ fun _ =>
      admissible_pi _ fun _ => admissible_run _ _
  · exact fun _ _ _ => trivial
  · exact fun _ _ _ => trivial
  · intro eval _ applyValue _ _ evalAllowed _ applyLoops _ _ m environment term result run
      k env scope isSelf
    subst scope
    subst isSelf
    constructor
    · intro isApplication
      subst isApplication
      simp only at run
      have first := fun value run => ((evalAllowed _ _ value run) k env rfl rfl).2 rfl
      generalize eval (env.extend (selfClosure env)) (.var 0) = looked at run first
      cases looked with
      | none => cases run
      | some value =>
        cases first value rfl
        exact applyLoops _ _ result run k env rfl rfl
    · intro isVariable
      subst isVariable
      cases run
      rfl
  · intros; trivial
  · intro eval _ evalAllowed _ function argument result run k env isSelf isArgument
    subst isSelf
    subst isArgument
    exact ((evalAllowed _ _ result run) k env rfl rfl).1 rfl
  · intros; trivial
  · intros; trivial

/-- Applying the value of `(lambda (x) (x x))` to itself has no outcome. -/
theorem selfClosure_noOutcome (env : Environment n k) :
    (applyValue (selfClosure env) (selfClosure env)).run = none := by
  cases run : (applyValue (selfClosure env) (selfClosure env)).run with
  | none => rfl
  | some result => exact (selfClosure_noResult k env result run).elim

/-- The application of `(lambda (x) (x x))` to itself, as a term of any
    scope. It has no free variables. -/
def omegaIn (m : Nat) : Term m :=
  .app (.lam (.app (.var 0) (.var 0))) (.lam (.app (.var 0) (.var 0)))

/-- Evaluating the self-application has no outcome in any environment. -/
theorem omegaIn_noOutcome (environment : Environment n m) :
    (eval environment (omegaIn m)).run = none := by
  have step : eval environment (omegaIn m)
      = applyValue (selfClosure environment) (selfClosure environment) := by
    simp [eval, omegaIn, selfClosure]
  rw [step]
  exact selfClosure_noOutcome environment

/-- Opening a closure whose body is the self-application has no outcome. -/
theorem applyClosure_omegaIn (environment : Environment n m) (argument : Value n) :
    (applyClosure (.syntax environment (omegaIn (m + 1))) argument).run = none := by
  have step : applyClosure (.syntax environment (omegaIn (m + 1))) argument
      = eval (environment.extend argument) (omegaIn (m + 1)) := by
    simp [applyClosure, applyValue]
  rw [step]
  exact omegaIn_noOutcome _

/-- A computation that starts with one that has no outcome has none. -/
theorem noOutcome_bind {computation : Computation α} (next : α → Computation β)
    (noOutcome : computation.run = none) : (computation >>= next).run = none := by
  change computation.run.bind (ExceptT.bindCont next) = none
  rw [noOutcome]
  rfl

/-- A computation without an outcome does not finish. -/
theorem not_finishes {computation : Computation α} (noOutcome : computation.run = none) :
    ¬ computation.Finishes := by
  rintro ⟨result, run⟩
  rw [noOutcome] at run
  cases run

end PiirakkaBook
