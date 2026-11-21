import Tartlet.Implementation.ReadBack
import Tartlet.Semantics.ReadBack
import Tartlet.Proofs.ExecutableEvaluation

namespace Tartlet.Implementation

open Tartlet.Semantics

private theorem readPlainNeutral_complete {type stored : Value n}
    (plain : PlainNeutralType type) (returns : (readNeutral neutral).Returns term) :
    (readTerm type (.neutral stored neutral)).Returns term := by
  cases type <;> simp [PlainNeutralType] at plain <;> (unfold readTerm; exact returns)

local macro "readback_completeness " recursor:ident derivation:ident : tactic =>
  `(tactic| (
    refine $recursor
      (motive_1 := fun type term _ => (readType type).Returns term)
      (motive_2 := fun type value term _ => (readTerm type value).Returns term)
      (motive_3 := fun neutral term _ => (readNeutral neutral).Returns term)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ $derivation
    all_goals
      intros
      first
      | exact readPlainNeutral_complete (by assumption) (by assumption)
      | (first | unfold readType | unfold readTerm | unfold readNeutral)
        repeat (
          apply Computation.bind_returns.mpr
          refine ⟨_, by (first
            | assumption
            | exact applyClosure_complete (by assumption)
            | exact applyValue_complete (by assumption)
            | exact projectFirst_complete (by assumption)
            | exact projectSecond_complete (by assumption)), ?_⟩)
        first | assumption | rfl))

theorem readType_complete (derivation : ReadsType type term) :
    (readType type).Returns term := by
  readback_completeness ReadsType.rec derivation

theorem readTerm_complete (derivation : ReadsTerm type value term) :
    (readTerm type value).Returns term := by
  readback_completeness ReadsTerm.rec derivation

theorem readNeutral_complete (derivation : ReadsNeutral neutral term) :
    (readNeutral neutral).Returns term := by
  readback_completeness ReadsNeutral.rec derivation

private theorem readback_sound :
    (∀ {n} (type : Value n) term, (readType type).Returns term → ReadsType type term) ∧
    (∀ {n} (neutral : Neutral n) term, (readNeutral neutral).Returns term → ReadsNeutral neutral term) ∧
    (∀ {n} (type value : Value n) term, (readTerm type value).Returns term → ReadsTerm type value term) := by
  refine readType.mutual_fixpoint_induct
    (fun run => ∀ {n} (type : Value n) term, (run type).Returns term → ReadsType type term)
    (fun run => ∀ {n} (neutral : Neutral n) term, (run neutral).Returns term → ReadsNeutral neutral term)
    (fun run => ∀ {n} (type value : Value n) term, (run type value).Returns term → ReadsTerm type value term)
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ =>
      Lean.Order.admissible_pi _ fun _ => Computation.admissible_returns _ _
  · exact Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ =>
      Lean.Order.admissible_pi _ fun _ => Computation.admissible_returns _ _
  · exact Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ =>
      Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi _ fun _ =>
      Computation.admissible_returns _ _
  · intro readType readNeutral readTerm ht hn hv n type term run
    dsimp only at run
    split at run <;> (try simp only [Computation.pure_returns, Computation.bind_returns,
      Computation.throw_returns] at run)
    · subst term; exact .nat
    · subst term; exact .atom
    · subst term; exact .trivial
    · subst term; exact .absurd
    · subst term; exact ReadsType.universe _
    · obtain ⟨_, domain, _, codomain, _, body, rfl⟩ := run
      exact .pi (ht _ _ domain) (applyClosure_sound codomain) (ht _ _ body)
    · obtain ⟨_, domain, _, codomain, _, body, rfl⟩ := run
      exact .sigma (ht _ _ domain) (applyClosure_sound codomain) (ht _ _ body)
    · obtain ⟨_, carrier, _, left, _, right, rfl⟩ := run
      exact .eq (ht _ _ carrier) (hv _ _ _ left) (hv _ _ _ right)
    · exact .neutral (hn _ _ run)
  · intro readNeutral readTerm hn hv n neutral term run
    cases neutral <;> simp only [Computation.pure_returns, Computation.bind_returns] at run
    · subst term; exact .var _
    · obtain ⟨_, function, _, argument, rfl⟩ := run
      exact .app (hn _ _ function) (hv _ _ _ argument)
    · obtain ⟨_, pair, rfl⟩ := run
      exact .car (hn _ _ pair)
    · obtain ⟨_, pair, rfl⟩ := run
      exact .cdr (hn _ _ pair)
    · obtain ⟨_, target, _, motive, _, base, _, step, rfl⟩ := run
      exact .indNat _ (hn _ _ target) (hv _ _ _ motive) (hv _ _ _ base) (hv _ _ _ step)
    · obtain ⟨_, proof, _, motive, _, base, rfl⟩ := run
      exact .replace _ (hn _ _ proof) (hv _ _ _ motive) (hv _ _ _ base)
    · obtain ⟨_, target, _, type, rfl⟩ := run
      exact .indAbsurd _ (hn _ _ target) (hv _ _ _ type)
  · intro readType readNeutral readTerm ht hn hv n type value term run
    dsimp only at run
    split at run <;> (try simp only [Computation.pure_returns, Computation.bind_returns,
      Computation.throw_returns] at run)
    · subst term; exact .zero
    · obtain ⟨_, predecessor, rfl⟩ := run
      exact .add1 (hv _ _ _ predecessor)
    · subst term; exact .sole _
    · subst term; exact .quote _
    · subst term; exact .same
    · exact ReadsTerm.universe _ (ht _ _ run)
    · obtain ⟨_, resultType, _, resultValue, _, result, rfl⟩ := run
      exact .lam (applyClosure_sound resultType) (applyValue_sound resultValue) (hv _ _ _ result)
    · obtain ⟨_, first, _, secondType, _, second, _, firstRead, _, secondRead, rfl⟩ := run
      exact .pair (projectFirst_sound first) (applyClosure_sound secondType) (projectSecond_sound second)
        (hv _ _ _ firstRead) (hv _ _ _ secondRead)
    · obtain ⟨_, target, rfl⟩ := run
      exact .absurd (hn _ _ target)
    all_goals exact .neutral (by trivial) (hn _ _ run)

theorem readType_sound (run : (readType type).Returns term) : ReadsType type term :=
  readback_sound.1 type term run

theorem readNeutral_sound (run : (readNeutral neutral).Returns term) : ReadsNeutral neutral term :=
  readback_sound.2.1 neutral term run

theorem readTerm_sound (run : (readTerm type value).Returns term) : ReadsTerm type value term :=
  readback_sound.2.2 type value term run

end Tartlet.Implementation
