import Tartlet.Proofs.LogicalRelation

/-!
# Logical relation for universes

A type at universe level `i` carries a relational interpretation. The
interpretation follows the heads of the two types. A universe that occurs
as a type uses its code from a strictly lower level.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

/-- A universe relation at each scope, with coherent ambient renamings. -/
structure UniverseCode (level : Nat) where
  relation : {n : Nat} → RelatedCandidate (Value.universe (n := n) level) (.universe level)
  reindex : ∀ {n m} (ρ : Renaming n m), (relation (n := n)).reindex ρ = relation (n := m)

/-- An equality relation consumes the carrier relation and related endpoint
    pairs. Reindexing also transports the endpoint evidence. -/
structure EqualityInterpretation where
  relation : ∀ {n} {A B a b c d : Value n} (carrier : RelatedCandidate A B),
    carrier.holds id a c → carrier.holds id b d → RelatedCandidate (.eq A a b) (.eq B c d)
  reindex : ∀ {n m} {A B a b c d : Value n} (carrier : RelatedCandidate A B)
    (initial : carrier.holds id a c) (final : carrier.holds id b d) (ρ : Renaming n m),
    (relation carrier initial final).reindex ρ =
      relation (carrier.reindex ρ) (carrier.relatedAfterRename ρ initial) (carrier.relatedAfterRename ρ final)

/-- Type interpretation at one level. Dependent binders require interpreted
    fibers at related arguments in every ambient scope. -/
inductive InterpretsRelated {level : Nat} (codes : (i : Fin level) → UniverseCode i.val)
    (equality : EqualityInterpretation) :
    {n : Nat} → {left right : Value n} → RelatedCandidate left right → Prop where
  | nat : InterpretsRelated codes equality (RelatedCandidate.nat (n := n))
  | atom : InterpretsRelated codes equality (RelatedCandidate.atom (n := n))
  | trivial : InterpretsRelated codes equality (RelatedCandidate.trivialType (n := n))
  | absurd : InterpretsRelated codes equality (RelatedCandidate.absurd (n := n))
  | unknown (heads : NeutralsAgree left right) (i j : Nat) :
      InterpretsRelated codes equality (RelatedCandidate.unknown heads i j)
  | sort {i : Nat} (below : i < level) :
      InterpretsRelated codes equality ((codes ⟨i, below⟩).relation (n := n))
  | eq {carrier : RelatedCandidate A B}
      (interpreted : InterpretsRelated codes equality carrier)
      (initial : carrier.holds id a c) (final : carrier.holds id b d) :
      InterpretsRelated codes equality (equality.relation carrier initial final)
  | pi {A B : Value n} {domain : RelatedCandidate A B} {family : RelatedClosureFamily domain leftClosure rightClosure}
      (interpreted : InterpretsRelated codes equality domain)
      (fibers : ∀ {m} {ρ : Renaming n m} {a b} (related : domain.holds ρ a b),
        InterpretsRelated codes equality (family.fiber related).relation) :
      InterpretsRelated codes equality (domain.pi family)
  | sigma {A B : Value n} {domain : RelatedCandidate A B} {family : RelatedClosureFamily domain leftClosure rightClosure}
      (interpreted : InterpretsRelated codes equality domain)
      (fibers : ∀ {m} {ρ : Renaming n m} {a b} (related : domain.holds ρ a b),
        InterpretsRelated codes equality (family.fiber related).relation) :
      InterpretsRelated codes equality (domain.sigma family)

theorem InterpretsRelated.reindex {left right : Value n} {relation : RelatedCandidate left right}
    (interpreted : InterpretsRelated codes equality relation) (ρ : Renaming n m) :
    InterpretsRelated codes equality (relation.reindex ρ) := by
  induction interpreted generalizing m with
  | nat =>
    rw [show RelatedCandidate.nat.reindex ρ = RelatedCandidate.nat from
      RelatedCandidate.ext_holds fun _ _ _ => Iff.rfl]
    exact .nat
  | atom =>
    rw [show RelatedCandidate.atom.reindex ρ = RelatedCandidate.atom from
      RelatedCandidate.ext_holds fun _ _ _ => Iff.rfl]
    exact .atom
  | trivial =>
    rw [show RelatedCandidate.trivialType.reindex ρ = RelatedCandidate.trivialType from
      RelatedCandidate.ext_holds fun _ _ _ => Iff.rfl]
    exact .trivial
  | absurd =>
    rw [show RelatedCandidate.absurd.reindex ρ = RelatedCandidate.absurd from
      RelatedCandidate.ext_holds fun _ _ _ => Iff.rfl]
    exact .absurd
  | unknown heads i j =>
    rw [RelatedCandidate.unknown_reindex]
    exact .unknown (heads.rename ρ) i j
  | sort below =>
    rw [(codes ⟨_, below⟩).reindex ρ]
    exact .sort below
  | eq _ initial final ih =>
    rw [equality.reindex]
    exact .eq (ih ρ) (RelatedCandidate.relatedAfterRename _ ρ initial) (RelatedCandidate.relatedAfterRename _ ρ final)
  | pi _ fibers domainIH _ =>
    rw [RelatedCandidate.pi_reindex]
    exact .pi (domainIH ρ) (fun related => fibers related)
  | sigma _ fibers domainIH _ =>
    rw [RelatedCandidate.sigma_reindex]
    exact .sigma (domainIH ρ) (fun related => fibers related)

/-- Interpreted type values are related at the universe. A blocked type is
    interpreted by the neutral relation at that universe level. -/
private def universeCode (codes : (i : Fin level) → UniverseCode i.val) (equality : EqualityInterpretation) :
    UniverseCode level where
  relation := {
    holds := fun _ left right => ∃ candidate : RelatedCandidate left right,
      InterpretsRelated codes equality candidate
    rename := by
      intro _ _ _ ρ _ _ related
      obtain ⟨candidate, interpreted⟩ := related
      exact ⟨candidate.reindex ρ, interpreted.reindex ρ⟩
    reflect := by
      intro _ _ _ _ heads
      exact ⟨_, .unknown heads level level⟩
    reify := by
      intro _ _ _ _ related
      obtain ⟨candidate, _⟩ := related
      obtain ⟨_, _, left, right, equal⟩ := candidate.typesAgree
      exact ⟨_, _, .universe level left, .universe level right, equal⟩
    typesAgree := Conversion.TypesAgree.refl (.universe level)
  }
  reindex := fun _ => RelatedCandidate.ext_holds fun _ _ _ => Iff.rfl

/-- Build the universe codes by recursion on levels. -/
def universeCodeAt (equality : EqualityInterpretation) (level : Nat) : UniverseCode level :=
  universeCode (fun lower => universeCodeAt equality lower.val) equality
termination_by level
decreasing_by exact lower.isLt

theorem universeCodeAt_holds (equality : EqualityInterpretation) (level : Nat)
    (ρ : Renaming n m) (left right : Value m) :
    ((universeCodeAt equality level).relation (n := n)).holds ρ left right ↔
    ∃ candidate : RelatedCandidate left right,
      InterpretsRelated (fun (lower : Fin level) => universeCodeAt equality lower.val) equality candidate := by
  rw [universeCodeAt]
  rfl

/-- Interpretation using the codes built from the universe hierarchy. -/
abbrev InterpretedAt (equality : EqualityInterpretation) (level : Nat)
    {left right : Value n} (candidate : RelatedCandidate left right) : Prop :=
  InterpretsRelated (fun (lower : Fin level) => universeCodeAt equality lower.val) equality candidate

/-- An interpretation can be used in the larger hierarchy needed by a
    composite type's maximum formation level. The type and relation stay
    the same. -/
theorem InterpretedAt.raise {left right : Value n} {candidate : RelatedCandidate left right}
    (interpreted : InterpretedAt equality lower candidate) (bound : lower ≤ upper) :
    InterpretedAt equality upper candidate := by
  induction interpreted with
  | nat => exact .nat
  | atom => exact .atom
  | trivial => exact .trivial
  | absurd => exact .absurd
  | unknown heads i j => exact .unknown heads i j
  | sort below => exact .sort (Nat.lt_of_lt_of_le below bound)
  | eq _ initial final ih => exact .eq ih initial final
  | pi _ _ domainIH fibersIH => exact .pi domainIH (fun related => fibersIH related)
  | sigma _ _ domainIH fibersIH => exact .sigma domainIH (fun related => fibersIH related)

private theorem interpretedFiber_eq {first second : RelatedFiber n}
    (left : first.left = second.left) (right : first.right = second.right)
    (compare : ∀ {other : RelatedCandidate first.left first.right},
      InterpretedAt equality level other → first.relation = other)
    (interpreted : InterpretedAt equality level second.relation) :
    first = second := by
  cases first
  cases second
  cases left
  cases right
  cases compare interpreted
  rfl

/-- The interpretation of a pair of values is independent of the
    universe bound when both interpretations exist. -/
theorem InterpretedAt.unique {left right : Value n} {candidate other : RelatedCandidate left right}
    (interpreted : InterpretedAt equality firstLevel candidate)
    (otherInterpretation : InterpretedAt equality secondLevel other) :
    candidate = other := by
  induction interpreted generalizing secondLevel with
  | nat => cases otherInterpretation; rfl
  | atom => cases otherInterpretation; rfl
  | trivial => cases otherInterpretation; rfl
  | absurd => cases otherInterpretation; rfl
  | unknown => cases otherInterpretation; rfl
  | sort _ => cases otherInterpretation; rfl
  | eq _ initial final carrierIH =>
    cases otherInterpretation with
    | eq otherCarrier _ _ => cases carrierIH otherCarrier; rfl
  | pi _ _ domainIH fiberIH | sigma _ _ domainIH fiberIH =>
    cases otherInterpretation
    all_goals
      rename_i otherDomain domainModel otherFamily fiberModels
      cases domainIH domainModel
      congr 1
      apply RelatedClosureFamily.ext_fiber
      intro _ ρ a b related
      exact interpretedFiber_eq
        (Applies.deterministic (RelatedClosureFamily.leftApplies _ related) (otherFamily.leftApplies related))
        (Applies.deterministic (RelatedClosureFamily.rightApplies _ related) (otherFamily.rightApplies related))
        (fun interpretation => fiberIH related interpretation) (fiberModels related)

theorem RelatedFiber.eq_of_interpreted {first second : RelatedFiber n}
    (left : first.left = second.left) (right : first.right = second.right)
    (firstModel : InterpretedAt equality i first.relation)
    (secondModel : InterpretedAt equality j second.relation) :
    first = second :=
  interpretedFiber_eq left right (fun other => firstModel.unique other) secondModel

end Tartlet.Proofs
