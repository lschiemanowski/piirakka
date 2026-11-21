import Tartlet.Proofs.Computation

namespace Tartlet.Implementation

open Tartlet.Semantics

theorem projectFirst_complete (derivation : ProjectsFirst pair value) :
    (projectFirst pair).Returns value := by
  cases derivation <;> simp [projectFirst]

local macro "evaluation_completeness " recursor:ident derivation:ident : tactic =>
  `(tactic| (
    refine $recursor
      (motive_1 := fun env term value _ => (eval env term).Returns value)
      (motive_2 := fun function argument value _ => (applyValue function argument).Returns value)
      (motive_3 := fun pair value _ => (projectSecond pair).Returns value)
      (motive_4 := fun proof motive base level value _ => (transport proof motive base level).Returns value)
      (motive_5 := fun target motive base step level value _ =>
        (inductNat target motive base step level).Returns value)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ $derivation
    all_goals
      intros
      first | unfold eval | unfold applyValue | unfold projectSecond |
        unfold transport | unfold inductNat
      repeat (apply Computation.bind_returns.mpr; refine ⟨_, by first | assumption |
        exact projectFirst_complete (by assumption), ?_⟩)
      first | assumption | rfl | exact projectFirst_complete (by assumption)))

theorem eval_complete (derivation : Evaluates env term value) :
    (eval env term).Returns value := by
  evaluation_completeness Evaluates.rec derivation

theorem applyValue_complete (derivation : Applies function argument value) :
    (applyValue function argument).Returns value := by
  evaluation_completeness Applies.rec derivation

theorem projectSecond_complete (derivation : ProjectsSecond pair value) :
    (projectSecond pair).Returns value := by
  evaluation_completeness ProjectsSecond.rec derivation

theorem transport_complete (derivation : Transports proof motive base level value) :
    (transport proof motive base level).Returns value := by
  evaluation_completeness Transports.rec derivation

theorem inductNat_complete (derivation : Inducts target motive base step level value) :
    (inductNat target motive base step level).Returns value := by
  evaluation_completeness Inducts.rec derivation

theorem applyClosure_complete (derivation : AppliesClosure closure argument value) :
    (applyClosure closure argument).Returns value :=
  applyValue_complete derivation

theorem projectFirst_sound (run : (projectFirst pair).Returns value) : ProjectsFirst pair value := by
  unfold projectFirst at run
  split at run <;> simp only [Computation.pure_returns, Computation.throw_returns] at run
  · subst value
    exact .pair
  · subst value
    exact .neutral

private theorem evaluation_sound {n : Nat} :
    (∀ {m} (env : Environment n m) term value, (eval env term).Returns value → Evaluates env term value) ∧
    (∀ (proof motive base : Value n) level value,
      (transport proof motive base level).Returns value → Transports proof motive base level value) ∧
    (∀ (function argument : Value n) value,
      (applyValue function argument).Returns value → Applies function argument value) ∧
    (∀ (target motive base step : Value n) level value,
      (inductNat target motive base step level).Returns value → Inducts target motive base step level value) ∧
    (∀ (pair : Value n) value, (projectSecond pair).Returns value → ProjectsSecond pair value) := by
  refine eval.mutual_fixpoint_induct
    (fun run => ∀ {m} (env : Environment n m) term value, (run env term).Returns value → Evaluates env term value)
    (fun run => ∀ proof motive base level value, (run proof motive base level).Returns value →
      Transports proof motive base level value)
    (fun run => ∀ function argument value, (run function argument).Returns value → Applies function argument value)
    (fun run => ∀ target motive base step level value, (run target motive base step level).Returns value →
      Inducts target motive base step level value)
    (fun run => ∀ pair value, (run pair).Returns value → ProjectsSecond pair value)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ =>
      Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi _ fun _ =>
      Computation.admissible_returns _ _
  · exact Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ =>
      Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ =>
      Lean.Order.admissible_pi _ fun _ => Computation.admissible_returns _ _
  · exact Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ =>
      Lean.Order.admissible_pi _ fun _ => Computation.admissible_returns _ _
  · exact Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ =>
      Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ =>
      Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi _ fun _ =>
      Computation.admissible_returns _ _
  · exact Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi _ fun _ =>
      Computation.admissible_returns _ _
  · intro eval transport applyValue inductNat projectSecond he ht ha hi hp m env term value run
    cases term <;> (try simp only [Computation.pure_returns, Computation.bind_returns] at run)
    case var => subst value; exact .var _
    case «universe» => subst value; exact Evaluates.universe _
    case the => exact .the _ (he _ _ _ run)
    case pi =>
      obtain ⟨_, domain, rfl⟩ := run
      exact .pi _ (he _ _ _ domain)
    case lam => subst value; exact .lam _
    case app =>
      obtain ⟨_, function, _, argument, result⟩ := run
      exact .app (he _ _ _ function) (he _ _ _ argument) (ha _ _ _ result)
    case sigma =>
      obtain ⟨_, domain, rfl⟩ := run
      exact .sigma _ (he _ _ _ domain)
    case cons =>
      obtain ⟨_, first, _, second, rfl⟩ := run
      exact .cons (he _ _ _ first) (he _ _ _ second)
    case car =>
      obtain ⟨_, pair, result⟩ := run
      exact .car (he _ _ _ pair) (projectFirst_sound result)
    case cdr =>
      obtain ⟨_, pair, result⟩ := run
      exact .cdr (he _ _ _ pair) (hp _ _ result)
    case nat => subst value; exact .nat
    case zero => subst value; exact .zero
    case add1 =>
      obtain ⟨_, predecessor, rfl⟩ := run
      exact .add1 (he _ _ _ predecessor)
    case indNat =>
      obtain ⟨_, target, _, motive, _, base, _, step, result⟩ := run
      exact .indNat _ (he _ _ _ target) (he _ _ _ motive) (he _ _ _ base) (he _ _ _ step)
        (hi _ _ _ _ _ _ result)
    case eq =>
      obtain ⟨_, carrier, _, left, _, right, rfl⟩ := run
      exact .eq (he _ _ _ carrier) (he _ _ _ left) (he _ _ _ right)
    case same => subst value; exact .same
    case replace =>
      obtain ⟨_, proof, _, motive, _, base, result⟩ := run
      exact .replace _ (he _ _ _ proof) (he _ _ _ motive) (he _ _ _ base) (ht _ _ _ _ _ result)
    case trivial => subst value; exact .trivial
    case sole => subst value; exact .sole
    case absurd => subst value; exact .absurd
    case indAbsurd =>
      obtain ⟨_, target, result⟩ := run
      split at result <;> simp only [Computation.pure_returns, Computation.bind_returns,
        Computation.throw_returns] at result
      obtain ⟨_, type, rfl⟩ := result
      exact .indAbsurd _ (he _ _ _ target) (he _ _ _ type)
    case atom => subst value; exact .atom
    case quote => subst value; exact .quote _
  · intro applyValue ha proof motive base level value run
    dsimp only at run
    split at run <;> simp only [Computation.pure_returns, Computation.bind_returns,
      Computation.throw_returns] at run
    · subst value
      exact .same
    · obtain ⟨_, left, _, right, rfl⟩ := run
      exact .neutral (ha _ _ _ left) (ha _ _ _ right)
  · intro eval applyValue he ha function argument value run
    dsimp only at run
    split at run
    · exact .beta (he _ _ _ run)
    · obtain ⟨_, applied, rfl⟩ := by
        simpa only [Computation.bind_returns, Computation.pure_returns] using run
      exact .neutral (ha _ _ _ applied)
    · exact False.elim (Computation.throw_returns run)
  · intro applyValue inductNat ha hi target motive base step level value run
    dsimp only at run
    split at run <;> simp only [Computation.pure_returns, Computation.bind_returns,
      Computation.throw_returns] at run
    · subst value
      exact .zero
    · obtain ⟨_, applied, _, hypothesis, result⟩ := run
      exact .add1 (ha _ _ _ applied) (hi _ _ _ _ _ _ hypothesis) (ha _ _ _ result)
    · obtain ⟨_, atZero, _, atTarget, rfl⟩ := run
      exact .neutral (ha _ _ _ atZero) (ha _ _ _ atTarget)
  · intro applyValue ha pair value run
    dsimp only at run
    split at run <;> simp only [Computation.pure_returns, Computation.bind_returns,
      Computation.throw_returns] at run
    · subst value
      exact .pair
    · obtain ⟨_, applied, rfl⟩ := run
      exact .neutral (ha _ _ _ applied)

theorem eval_sound (run : (eval env term).Returns value) : Evaluates env term value :=
  evaluation_sound.1 env term value run

theorem applyValue_sound (run : (applyValue function argument).Returns value) : Applies function argument value :=
  evaluation_sound.2.2.1 function argument value run

theorem applyClosure_sound (run : (applyClosure closure argument).Returns value) :
    AppliesClosure closure argument value :=
  applyValue_sound run

theorem projectSecond_sound (run : (projectSecond pair).Returns value) : ProjectsSecond pair value :=
  evaluation_sound.2.2.2.2 pair value run

theorem transport_sound (run : (transport proof motive base level).Returns value) :
    Transports proof motive base level value :=
  evaluation_sound.2.1 proof motive base level value run

theorem inductNat_sound (run : (inductNat target motive base step level).Returns value) :
    Inducts target motive base step level value :=
  evaluation_sound.2.2.2.1 target motive base step level value run

end Tartlet.Implementation
