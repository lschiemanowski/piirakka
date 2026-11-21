import Tartlet.Implementation.Check
import Tartlet.Semantics.Program
import Tartlet.Proofs.ExecutableConversion

namespace Tartlet.Implementation

open Tartlet.Semantics

local macro "typing_completeness " recursor:ident derivation:ident : tactic =>
  `(tactic| (
    refine $recursor
      (motive_1 := fun context expression term type _ =>
        (synth context expression).Returns ⟨term, type⟩)
      (motive_2 := fun context expression expected term _ =>
        (check context expression expected).Returns term)
      (motive_3 := fun context expression term type level _ =>
        (formType context expression).Returns ⟨term, type, level⟩)
      (motive_4 := fun context expression domain term motive level _ =>
        (formFamily context expression domain).Returns ⟨term, motive, level⟩)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ $derivation
    all_goals
      intros
      (first | unfold synth | unfold check | unfold formType | unfold formFamily)
      try (
        split
        all_goals
          first
          | contradiction
          | cases ‹Synthesizes _ (.lam _) _ _›
          | cases ‹Synthesizes _ (.cons ..) _ _›
          | cases ‹Synthesizes _ .zero _ _›
          | cases ‹Synthesizes _ (.add1 _) _ _›
          | cases ‹Synthesizes _ .sole _ _›
          | cases ‹Synthesizes _ (.quote _) _ _›
          | cases ‹Synthesizes _ .same _ _›
          | (injection ‹Value.pi _ _ = Value.pi _ _›; subst_vars)
          | (injection ‹Value.sigma _ _ = Value.sigma _ _›; subst_vars)
          | (injection ‹Value.eq _ _ _ = Value.eq _ _ _›; subst_vars)
          | skip)
    all_goals
      repeat (
        apply Computation.bind_returns.mpr
        refine ⟨_, by (first
          | assumption
          | exact eval_complete (by assumption)
          | exact applyClosure_complete (by assumption)
          | exact applyValue_complete (by assumption)
          | exact projectFirst_complete (by assumption)
          | exact compareTypes_complete (by assumption)
          | exact compareValues_complete (by assumption)), ?_⟩)
      first | assumption | rfl))

theorem synth_complete (derivation : Synthesizes context expression term type) :
    (synth context expression).Returns ⟨term, type⟩ := by
  typing_completeness Synthesizes.rec derivation

theorem check_complete (derivation : Checks context expression expected term) :
    (check context expression expected).Returns term := by
  typing_completeness Checks.rec derivation

theorem formType_complete (derivation : FormsType context expression term type level) :
    (formType context expression).Returns ⟨term, type, level⟩ := by
  typing_completeness FormsType.rec derivation

theorem formFamily_complete (derivation : FormsFamily context expression domain term motive level) :
    (formFamily context expression domain).Returns ⟨term, motive, level⟩ := by
  typing_completeness FormsFamily.rec derivation

theorem normalize_complete (derivation : NormalizesExpr context expression output) :
    (normalize context expression).Returns output := by
  cases derivation
  unfold normalize
  rw [Computation.bind_of_returns (synth_complete (by assumption))]
  rw [Computation.bind_of_returns (eval_complete (by assumption))]
  rw [Computation.bind_of_returns (readType_complete (by assumption))]
  rw [Computation.bind_of_returns (readTerm_complete (by assumption))]
  rfl

private theorem typing_sound :
    (∀ {n} (context : SemanticContext n) expression result,
      (synth context expression).Returns result → Synthesizes context expression result.term result.type) ∧
    (∀ {n} (context : SemanticContext n) expression domain result,
      (formFamily context expression domain).Returns result →
        FormsFamily context expression domain result.term result.value result.level) ∧
    (∀ {n} (context : SemanticContext n) expression result,
      (formType context expression).Returns result → FormsType context expression result.term result.value result.level) ∧
    (∀ {n} (context : SemanticContext n) expression expected term,
      (check context expression expected).Returns term → Checks context expression expected term) := by
  refine synth.mutual_fixpoint_induct
    (fun run => ∀ {n} (context : SemanticContext n) expression result,
      (run context expression).Returns result → Synthesizes context expression result.term result.type)
    (fun run => ∀ {n} (context : SemanticContext n) expression domain result,
      (run context expression domain).Returns result →
        FormsFamily context expression domain result.term result.value result.level)
    (fun run => ∀ {n} (context : SemanticContext n) expression result,
      (run context expression).Returns result → FormsType context expression result.term result.value result.level)
    (fun run => ∀ {n} (context : SemanticContext n) expression expected term,
      (run context expression expected).Returns term → Checks context expression expected term)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ =>
      Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi _ fun _ =>
      Computation.admissible_returns _ _
  · exact Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ =>
      Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ =>
      Lean.Order.admissible_pi _ fun _ => Computation.admissible_returns _ _
  · exact Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ =>
      Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi _ fun _ =>
      Computation.admissible_returns _ _
  · exact Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ =>
      Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ =>
      Lean.Order.admissible_pi _ fun _ => Computation.admissible_returns _ _
  · intro synth formFamily formType check hs hf ht hc n context expression result run
    cases expression <;> simp only [Computation.pure_returns, Computation.bind_returns,
      Computation.throw_returns] at run
    case var => subst result; exact .var _
    case «universe» => subst result; exact Synthesizes.universe _
    case nat => subst result; exact .nat
    case atom => subst result; exact .atom
    case trivial => subst result; exact .trivial
    case absurd => subst result; exact .absurd
    case the =>
      obtain ⟨_, formed, _, checked, rfl⟩ := run
      exact .ann (ht _ _ _ formed) (hc _ _ _ _ checked)
    case pi =>
      obtain ⟨_, domain, _, codomain, rfl⟩ := run
      exact .pi (ht _ _ _ domain) (ht _ _ _ codomain)
    case sigma =>
      obtain ⟨_, domain, _, codomain, rfl⟩ := run
      exact .sigma (ht _ _ _ domain) (ht _ _ _ codomain)
    case app =>
      obtain ⟨⟨functionTerm, functionType⟩, function, run⟩ := run
      dsimp only at run
      split at run <;> simp only [Computation.pure_returns, Computation.bind_returns,
        Computation.throw_returns] at run
      obtain ⟨_, argument, _, evaluated, _, applied, rfl⟩ := run
      exact .app (hs _ _ _ function) (hc _ _ _ _ argument) (eval_sound evaluated) (applyClosure_sound applied)
    case car =>
      obtain ⟨⟨pairTerm, pairType⟩, pair, run⟩ := run
      dsimp only at run
      split at run <;> simp only [Computation.pure_returns, Computation.throw_returns] at run
      subst result
      exact .car (hs _ _ _ pair)
    case cdr =>
      obtain ⟨⟨pairTerm, pairType⟩, pair, run⟩ := run
      dsimp only at run
      split at run <;> simp only [Computation.pure_returns, Computation.bind_returns,
        Computation.throw_returns] at run
      obtain ⟨_, evaluated, _, first, _, applied, rfl⟩ := run
      exact .cdr (hs _ _ _ pair) (eval_sound evaluated) (projectFirst_sound first)
        (applyClosure_sound applied)
    case eq =>
      obtain ⟨_, carrier, _, left, _, right, rfl⟩ := run
      exact .eq (ht _ _ _ carrier) (hc _ _ _ _ left) (hc _ _ _ _ right)
    case indNat =>
      obtain ⟨_, target, _, motive, _, atZero, _, base, _, step, _, evaluated, _, atTarget, rfl⟩ := run
      exact .indNat (hc _ _ _ _ target) (hf _ _ _ _ motive) (applyValue_sound atZero)
        (hc _ _ _ _ base) (hc _ _ _ _ step) (eval_sound evaluated) (applyValue_sound atTarget)
    case replace =>
      obtain ⟨⟨proofTerm, proofType⟩, proof, run⟩ := run
      dsimp only at run
      split at run <;> simp only [Computation.pure_returns, Computation.bind_returns,
        Computation.throw_returns] at run
      obtain ⟨_, motive, _, atLeft, _, base, _, atRight, rfl⟩ := run
      exact .replace (hs _ _ _ proof) (hf _ _ _ _ motive) (applyValue_sound atLeft)
        (hc _ _ _ _ base) (applyValue_sound atRight)
    case indAbsurd =>
      obtain ⟨_, target, _, type, rfl⟩ := run
      exact .indAbsurd (hc _ _ _ _ target) (ht _ _ _ type)
  · intro synth formType hs ht n context expression domain result run
    dsimp only at run
    split at run <;> simp only [Computation.bind_returns, Computation.pure_returns] at run
    · obtain ⟨_, body, rfl⟩ := run
      exact .lam (ht _ _ _ body)
    · obtain ⟨⟨motiveTerm, motiveType⟩, motive, run⟩ := run
      dsimp only at run
      split at run <;> simp only [Computation.bind_returns, Computation.throw_returns] at run
      obtain ⟨⟨⟩, agreement, _, atFresh, run⟩ := run
      split at run <;> simp only [Computation.bind_returns, Computation.pure_returns,
        Computation.throw_returns] at run
      obtain ⟨_, evaluated, rfl⟩ := run
      exact .synth (hs _ _ _ motive) (compareTypes_sound agreement) (applyClosure_sound atFresh)
        (eval_sound evaluated)
  · intro synth hs n context expression result run
    simp only [Computation.bind_returns] at run
    obtain ⟨⟨typeTerm, type⟩, synthesized, run⟩ := run
    dsimp only at run
    split at run <;> simp only [Computation.bind_returns, Computation.pure_returns,
      Computation.throw_returns] at run
    obtain ⟨_, evaluated, rfl⟩ := run
    exact .type (hs _ _ _ synthesized) (eval_sound evaluated)
  · intro synth check hs hc n context expression expected term run
    dsimp only at run
    split at run
    · split at run <;> simp only [Computation.bind_returns, Computation.pure_returns,
        Computation.throw_returns] at run
      obtain ⟨_, codomain, _, body, rfl⟩ := run
      exact .lam (applyClosure_sound codomain) (hc _ _ _ _ body)
    · split at run <;> simp only [Computation.bind_returns, Computation.pure_returns,
        Computation.throw_returns] at run
      obtain ⟨_, first, _, evaluated, _, codomain, _, second, rfl⟩ := run
      exact .cons (hc _ _ _ _ first) (eval_sound evaluated) (applyClosure_sound codomain) (hc _ _ _ _ second)
    · split at run <;> simp only [Computation.pure_returns, Computation.throw_returns] at run
      subst term
      exact .zero
    · split at run <;> simp only [Computation.bind_returns, Computation.pure_returns,
        Computation.throw_returns] at run
      obtain ⟨_, predecessor, rfl⟩ := run
      exact .add1 (hc _ _ _ _ predecessor)
    · split at run <;> simp only [Computation.pure_returns, Computation.throw_returns] at run
      subst term
      exact .sole
    · split at run <;> simp only [Computation.pure_returns, Computation.throw_returns] at run
      subst term
      exact .quote _
    · split at run <;> simp only [Computation.bind_returns, Computation.pure_returns,
        Computation.throw_returns] at run
      obtain ⟨⟨⟩, compared, rfl⟩ := run
      exact .same (compareValues_sound compared)
    · simp only [Computation.bind_returns, Computation.pure_returns] at run
      obtain ⟨_, synthesized, ⟨⟩, agreement, rfl⟩ := run
      exact .conv (hs _ _ _ synthesized) (compareTypes_sound agreement)

theorem synth_sound (run : (synth context expression).Returns ⟨term, type⟩) :
    Synthesizes context expression term type :=
  typing_sound.1 context expression ⟨term, type⟩ run

theorem check_sound (run : (check context expression expected).Returns term) :
    Checks context expression expected term :=
  typing_sound.2.2.2 context expression expected term run

theorem formType_sound (run : (formType context expression).Returns ⟨term, type, level⟩) :
    FormsType context expression term type level :=
  typing_sound.2.2.1 context expression ⟨term, type, level⟩ run

theorem formFamily_sound (run : (formFamily context expression domain).Returns ⟨term, motive, level⟩) :
    FormsFamily context expression domain term motive level :=
  typing_sound.2.1 context expression domain ⟨term, motive, level⟩ run

theorem normalize_sound (run : (normalize context expression).Returns output) :
    NormalizesExpr context expression output := by
  unfold normalize at run
  simp only [Computation.bind_returns, Computation.pure_returns] at run
  obtain ⟨⟨_, _⟩, synthesized, _, evaluated, _, typeRead, _, termRead, rfl⟩ := run
  constructor
  · exact synth_sound synthesized
  · exact eval_sound evaluated
  · exact readType_sound typeRead
  · exact readTerm_sound termRead

end Tartlet.Implementation
