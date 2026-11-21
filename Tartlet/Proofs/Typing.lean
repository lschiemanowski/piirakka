import Tartlet.Semantics.Typing
import Tartlet.Proofs.Evaluation

namespace Tartlet.Semantics

-- Compare exact outputs, including closure representations and inferred
-- levels. The checking-only forms cannot use the synthesis premise of Conv.
local macro "typing_determinism " recursor:ident first:ident : tactic =>
  `(tactic| (
    refine $recursor
      (motive_1 := fun context expr term type _ => ∀ {other otherType},
        Synthesizes context expr other otherType → term = other ∧ type = otherType)
      (motive_2 := fun context expr type term _ => ∀ {other},
        Checks context expr type other → term = other)
      (motive_3 := fun context expr term type level _ => ∀ {other otherType otherLevel},
        FormsType context expr other otherType otherLevel → term = other ∧ type = otherType ∧ level = otherLevel)
      (motive_4 := fun context expr domain term motive level _ => ∀ {other otherMotive otherLevel},
        FormsFamily context expr domain other otherMotive otherLevel →
          term = other ∧ motive = otherMotive ∧ level = otherLevel)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ $first
    all_goals
      intros
      rename_i second
      cases second
      all_goals
        first
        | cases ‹Synthesizes _ (.lam _) _ _›
        | cases ‹Synthesizes _ (.cons _ _) _ _›
        | cases ‹Synthesizes _ .zero _ _›
        | cases ‹Synthesizes _ (.add1 _) _ _›
        | cases ‹Synthesizes _ .sole _ _›
        | cases ‹Synthesizes _ (.quote _) _ _›
        | cases ‹Synthesizes _ .same _ _›
        | grind [Evaluates.deterministic, Applies.deterministic, ProjectsFirst.deterministic]))

theorem Synthesizes.deterministic {context : SemanticContext n} {expr : Expr n}
    (first : Synthesizes context expr term type)
    (second : Synthesizes context expr other otherType) :
    term = other ∧ type = otherType := by
  revert other otherType second
  typing_determinism Synthesizes.rec first

theorem Checks.deterministic {context : SemanticContext n} {expr : Expr n}
    (first : Checks context expr type term)
    (second : Checks context expr type other) :
    term = other := by
  revert other second
  typing_determinism Checks.rec first

theorem FormsType.deterministic {context : SemanticContext n} {expr : Expr n} {type : Value n}
    (first : FormsType context expr term type level)
    (second : FormsType context expr other otherType otherLevel) :
    term = other ∧ type = otherType ∧ level = otherLevel := by
  revert other otherType otherLevel second
  typing_determinism FormsType.rec first

theorem FormsFamily.deterministic {context : SemanticContext n} {expr : Expr n}
    (first : FormsFamily context expr domain term motive level)
    (second : FormsFamily context expr domain other otherMotive otherLevel) :
    term = other ∧ motive = otherMotive ∧ level = otherLevel := by
  revert other otherMotive otherLevel second
  typing_determinism FormsFamily.rec first

local macro "typing_erasure " recursor:ident typing:ident : tactic =>
  `(tactic| (
    refine $recursor
      (motive_1 := fun context _ term type _ => Synthesizes context term.eraseLevels term type)
      (motive_2 := fun context _ type term _ => Checks context term.eraseLevels type term)
      (motive_3 := fun context _ term type level _ => FormsType context term.eraseLevels term type level)
      (motive_4 := fun context _ domain term motive level _ =>
        FormsFamily context term.eraseLevels domain term motive level)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ $typing
    all_goals
      intros
      simp (config := { failIfUnchanged := false }) only [Syntax.eraseLevels]
    all_goals
      first
      | exact .conv (by assumption) (by assumption)
      | exact .synth (by assumption) (by assumption) (by assumption) (by assumption)
      | exact Checks.lam (by assumption) (by assumption)
      | exact Checks.cons (by assumption) (by assumption) (by assumption) (by assumption)
      | exact Checks.zero
      | exact Checks.add1 (by assumption)
      | exact Checks.sole
      | exact Checks.quote _
      | exact Checks.same (by assumption)
      | exact FormsFamily.lam (by assumption)
      | (constructor <;> assumption)
  ))

/-- Erasing an elaboration and checking it again preserves the exact
    output of synthesis, including its inferred elimination levels. -/
theorem Synthesizes.rechecksElaboration {context : SemanticContext n}
    (typing : Synthesizes context expression term type) :
    Synthesizes context term.eraseLevels term type := by
  typing_erasure Synthesizes.rec typing

theorem Checks.rechecksElaboration {context : SemanticContext n}
    (typing : Checks context expression type term) :
    Checks context term.eraseLevels type term := by
  typing_erasure Checks.rec typing

theorem FormsType.rechecksElaboration {context : SemanticContext n} {type : Value n}
    (typing : FormsType context expression term type level) :
    FormsType context term.eraseLevels term type level := by
  typing_erasure FormsType.rec typing

theorem FormsFamily.rechecksElaboration {context : SemanticContext n}
    (typing : FormsFamily context expression domain term value level) :
    FormsFamily context term.eraseLevels domain term value level := by
  typing_erasure FormsFamily.rec typing

end Tartlet.Semantics
