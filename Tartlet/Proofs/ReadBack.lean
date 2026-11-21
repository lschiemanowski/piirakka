import Tartlet.Semantics.ReadBack
import Tartlet.Proofs.Evaluation

namespace Tartlet.Semantics

-- Induct on the first read-back. The fallback guard makes the dedicated
-- type-directed cases disjoint from plain neutral read-back.
local macro "readback_determinism " recursor:ident first:ident : tactic =>
  `(tactic| (
    refine $recursor
      (motive_1 := fun type term _ => ∀ {other}, ReadsType type other → term = other)
      (motive_2 := fun type value term _ => ∀ {other}, ReadsTerm type value other → term = other)
      (motive_3 := fun neutral term _ => ∀ {other}, ReadsNeutral neutral other → term = other)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ $first
    all_goals
      intros
      rename_i second
      cases second <;>
        grind [PlainNeutralType, Applies.deterministic, ProjectsFirst.deterministic, ProjectsSecond.deterministic]))

theorem ReadsType.deterministic {type : Value n}
    (first : ReadsType type left) (second : ReadsType type right) : left = right := by
  revert right second
  readback_determinism ReadsType.rec first

theorem ReadsTerm.deterministic {type value : Value n}
    (first : ReadsTerm type value left) (second : ReadsTerm type value right) : left = right := by
  revert right second
  readback_determinism ReadsTerm.rec first

theorem ReadsNeutral.deterministic {neutral : Neutral n}
    (first : ReadsNeutral neutral left) (second : ReadsNeutral neutral right) : left = right := by
  revert right second
  readback_determinism ReadsNeutral.rec first

theorem PlainNeutralType.rename {type : Value n} (plain : PlainNeutralType type) (ρ : Renaming n m) :
    PlainNeutralType (type.rename ρ) := by
  cases type <;> simp only [Value.rename, PlainNeutralType] at plain ⊢

-- Under a binder the induction hypothesis uses the lifted renaming.
-- Applications at the fresh variable use that same lifting.
local macro "readback_renaming " recursor:ident derivation:ident ρ:ident : tactic =>
  `(tactic| (
    refine $recursor
      (motive_1 := fun {n} type term _ => ∀ {m} (ρ : Renaming n m),
        ReadsType (type.rename ρ) (term.rename ρ))
      (motive_2 := fun {n} type value term _ => ∀ {m} (ρ : Renaming n m),
        ReadsTerm (type.rename ρ) (value.rename ρ) (term.rename ρ))
      (motive_3 := fun {n} neutral term _ => ∀ {m} (ρ : Renaming n m),
        ReadsNeutral (neutral.rename ρ) (term.rename ρ))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ $derivation $ρ
    all_goals
      intros
      rename_i ρ
      simp only [Syntax.rename, Value.rename, Closure.rename, Neutral.rename,
        TypedValue.rename_type, TypedValue.rename_value]
      constructor! <;>
        (try simp only [TypedValue.rename_type, TypedValue.rename_value]) <;> first
        | (solve | apply_assumption)
        | exact AppliesClosure.rename_at_fresh (by assumption) ρ
        | exact Applies.rename_at_fresh (by assumption) ρ
        | exact Applies.rename (by assumption) ρ
        | exact ProjectsFirst.rename (by assumption) ρ
        | exact ProjectsSecond.rename (by assumption) ρ
        | exact PlainNeutralType.rename (by assumption) ρ))

theorem ReadsType.rename {type : Value n} (derivation : ReadsType type term) (ρ : Renaming n m) :
    ReadsType (type.rename ρ) (term.rename ρ) := by
  readback_renaming ReadsType.rec derivation ρ

theorem ReadsTerm.rename {type : Value n} (derivation : ReadsTerm type value term) (ρ : Renaming n m) :
    ReadsTerm (type.rename ρ) (value.rename ρ) (term.rename ρ) := by
  readback_renaming ReadsTerm.rec derivation ρ

theorem ReadsNeutral.rename {neutral : Neutral n} (derivation : ReadsNeutral neutral term)
    (ρ : Renaming n m) :
    ReadsNeutral (neutral.rename ρ) (term.rename ρ) := by
  readback_renaming ReadsNeutral.rec derivation ρ

end Tartlet.Semantics
