import Tartlet.Proofs.Renaming

namespace Tartlet.Semantics

/-- Both first projections of the same value give the same result. -/
theorem ProjectsFirst.deterministic {pair : Value n} (first : ProjectsFirst pair left)
    (second : ProjectsFirst pair right) : left = right := by
  cases first <;> cases second <;> rfl

-- Use the same mutual motives for each evaluation judgment. In each case,
-- invert the second derivation and equate corresponding premise results.
local macro "evaluation_determinism " recursor:ident first:ident : tactic =>
  `(tactic| (
    refine $recursor
      (motive_1 := fun env term value _ => ∀ {other}, Evaluates env term other → value = other)
      (motive_2 := fun f a value _ => ∀ {other}, Applies f a other → value = other)
      (motive_3 := fun p value _ => ∀ {other}, ProjectsSecond p other → value = other)
      (motive_4 := fun p motive base i value _ => ∀ {other}, Transports p motive base i other → value = other)
      (motive_5 := fun t motive base step i value _ => ∀ {other}, Inducts t motive base step i other → value = other)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ $first
    all_goals
      intros
      rename_i second
      cases second <;> grind [ProjectsFirst.deterministic]))

theorem Evaluates.deterministic {env : Environment n m} {term : Term m}
    (first : Evaluates env term left) (second : Evaluates env term right) : left = right := by
  revert right second
  evaluation_determinism Evaluates.rec first

theorem Applies.deterministic
    (first : Applies function argument left) (second : Applies function argument right) : left = right := by
  revert right second
  evaluation_determinism Applies.rec first

theorem ProjectsSecond.deterministic {pair : Value n}
    (first : ProjectsSecond pair left) (second : ProjectsSecond pair right) : left = right := by
  revert right second
  evaluation_determinism ProjectsSecond.rec first

theorem Transports.deterministic
    (first : Transports proof motive base level left) (second : Transports proof motive base level right) : left = right := by
  revert right second
  evaluation_determinism Transports.rec first

theorem Inducts.deterministic
    (first : Inducts target motive base step level left) (second : Inducts target motive base step level right) : left = right := by
  revert right second
  evaluation_determinism Inducts.rec first

theorem ProjectsFirst.rename {pair : Value n} (projection : ProjectsFirst pair result)
    (ρ : Renaming n m) :
    ProjectsFirst (pair.rename ρ) (result.rename ρ) := by
  cases projection <;> constructor

-- Evaluation keeps the term's lexical slots. Only the ambient references
-- in the environment, arguments, and result change.
local macro "evaluation_renaming " recursor:ident derivation:ident ρ:ident : tactic =>
  `(tactic| (
    refine $recursor
      (motive_1 := fun env term value _ => Evaluates (env.rename $ρ) term (value.rename $ρ))
      (motive_2 := fun f a value _ => Applies (f.rename $ρ) (a.rename $ρ) (value.rename $ρ))
      (motive_3 := fun p value _ => ProjectsSecond (p.rename $ρ) (value.rename $ρ))
      (motive_4 := fun p motive base i value _ => Transports (p.rename $ρ)
        (motive.rename $ρ) (base.rename $ρ) i (value.rename $ρ))
      (motive_5 := fun t motive base step i value _ => Inducts (t.rename $ρ)
        (motive.rename $ρ) (base.rename $ρ) (step.rename $ρ) i (value.rename $ρ))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ $derivation
    all_goals
      intros
      simp (config := { failIfUnchanged := false }) only [Value.rename, Neutral.rename, Closure.rename,
        TypedValue.rename, Environment.rename, ← Environment.lookup_rename, Closure.constant_rename,
        indNatStepType_rename] at *
      first
      | (constructor <;> assumption)
      | exact .car (by assumption) (ProjectsFirst.rename (by assumption) $ρ)))

/-- Evaluating in a renamed ambient scope preserves the lexical term and
    returns the corresponding renamed value. -/
theorem Evaluates.rename {env : Environment n slots} (derivation : Evaluates env term value)
    (ρ : Renaming n m) :
    Evaluates (env.rename ρ) term (value.rename ρ) := by
  evaluation_renaming Evaluates.rec derivation ρ

theorem Applies.rename {function : Value n}
    (derivation : Applies function argument value) (ρ : Renaming n m) :
    Applies (function.rename ρ) (argument.rename ρ) (value.rename ρ) := by
  evaluation_renaming Applies.rec derivation ρ

theorem ProjectsSecond.rename {pair : Value n}
    (derivation : ProjectsSecond pair value) (ρ : Renaming n m) :
    ProjectsSecond (pair.rename ρ) (value.rename ρ) := by
  evaluation_renaming ProjectsSecond.rec derivation ρ

theorem Transports.rename {proof : Value n}
    (derivation : Transports proof motive base level value) (ρ : Renaming n m) :
    Transports (proof.rename ρ) (motive.rename ρ) (base.rename ρ) level
      (value.rename ρ) := by
  evaluation_renaming Transports.rec derivation ρ

theorem Inducts.rename {target : Value n}
    (derivation : Inducts target motive base step level value) (ρ : Renaming n m) :
    Inducts (target.rename ρ) (motive.rename ρ) (base.rename ρ) (step.rename ρ) level
      (value.rename ρ) := by
  evaluation_renaming Inducts.rec derivation ρ

/-- Rename an application under a binder, carrying the fresh variable
    to the fresh variable of the renamed domain. -/
theorem Applies.rename_at_fresh {function domain : Value n}
    (application : Applies function.weaken domain.freshNeutral value) (ρ : Renaming n m) :
    Applies (function.rename ρ).weaken (domain.rename ρ).freshNeutral (value.rename ρ.lift) := by
  simpa only [Value.weaken_rename, Value.freshNeutral_rename] using application.rename ρ.lift

theorem AppliesClosure.rename_at_fresh {closure : Closure n} {domain : Value n}
    (application : AppliesClosure closure.weaken domain.freshNeutral value) (ρ : Renaming n m) :
    AppliesClosure (closure.rename ρ).weaken (domain.rename ρ).freshNeutral (value.rename ρ.lift) :=
  Applies.rename_at_fresh (function := .lam closure) application ρ

end Tartlet.Semantics
