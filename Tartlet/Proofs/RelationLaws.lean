import Tartlet.Proofs.Equality

/-!
# Laws of interpreted relations

Symmetry, transitivity, and agreement on membership for interpretations
with a common type let us compare dependent fibers computed at different
but related arguments.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

def RelatedCandidate.flip {A B : Value n} (R : RelatedCandidate A B) : RelatedCandidate B A where
  holds := fun ρ x y => R.holds ρ y x
  rename := fun {_ _ _} σ {_ _} member => R.rename σ member
  reflect := fun {_} ρ {_ _} heads => R.reflect ρ heads.symm
  reify := fun {_ _ _ _} member => (R.reify member).symm
  typesAgree := R.typesAgree.symm

def RelatedCandidate.comp {A B C : Value n} (R : RelatedCandidate A B)
    (S : RelatedCandidate B C) : RelatedCandidate A C where
  holds := fun ρ x z => ∃ y, R.holds ρ x y ∧ S.holds ρ y z
  rename := fun {_ _ _} σ {_ _} ⟨y, left, right⟩ => ⟨y.rename σ, R.rename σ left, S.rename σ right⟩
  reflect := by
    intro _ ρ left right heads
    have original := heads
    obtain ⟨_, _, read, _, _⟩ := heads
    exact ⟨.neutral (B.rename ρ) left, R.reflect ρ (.refl read), S.reflect ρ original⟩
  reify := fun {_ _ _ _} ⟨_, left, right⟩ => (R.reify left).trans (S.reify right)
  typesAgree := R.typesAgree.trans S.typesAgree

def RelatedFiber.flip (F : RelatedFiber n) : RelatedFiber n :=
  ⟨F.right, F.left, F.relation.flip⟩

def RelatedClosureFamily.flip {A B : Value n} {R : RelatedCandidate A B}
    {left right : Closure n} (F : RelatedClosureFamily R left right) :
    RelatedClosureFamily R.flip right left where
  fiber := fun {_ _ _ _} h => (F.fiber h).flip
  leftApplies := fun {_ _ _ _} h => F.rightApplies h
  rightApplies := fun {_ _ _ _} h => F.leftApplies h

private theorem RelatedNaturals.symm {a b : Value n} (h : RelatedNaturals a b) :
    RelatedNaturals b a := by
  induction h with
  | zero => exact .zero
  | add1 _ ih => exact .add1 ih
  | neutral heads => exact .neutral heads.symm

private theorem RelatedCandidate.flip_nat :
    (RelatedCandidate.nat (n := n)).flip = .nat :=
  ext_holds fun _ _ _ => ⟨RelatedNaturals.symm, RelatedNaturals.symm⟩

private theorem RelatedCandidate.flip_atom :
    (RelatedCandidate.atom (n := n)).flip = .atom := by
  apply ext_holds
  intro m _ _ _
  have symm {a b : Value m} (h : RelatedAtoms a b) : RelatedAtoms b a := by
    cases h with
    | quote symbol => exact .quote symbol
    | neutral heads => exact .neutral heads.symm
  exact ⟨symm, symm⟩

private theorem RelatedCandidate.flip_unknown {a b : Neutral n} (heads : NeutralsAgree a b)
    (i j : Nat) : (RelatedCandidate.unknown heads i j).flip = .unknown heads.symm j i := by
  apply ext_holds
  intro _ _ _ _
  constructor <;> intro h <;> cases h with
  | neutral left right heads => exact .neutral right left heads.symm

private theorem RelatedCandidate.flip_pi {A B : Value n} {R : RelatedCandidate A B}
    {left right : Closure n} (F : RelatedClosureFamily R left right) :
    (R.pi F).flip = R.flip.pi F.flip := by
  apply ext_holds
  intro _ _ _ _
  constructor <;> intro h _ σ _ _ arguments <;>
    obtain ⟨_, _, first, second, result⟩ := h σ arguments <;>
    exact ⟨_, _, second, first, result⟩

private theorem RelatedCandidate.flip_sigma {A B : Value n} {R : RelatedCandidate A B}
    {left right : Closure n} (F : RelatedClosureFamily R left right) :
    (R.sigma F).flip = R.flip.sigma F.flip := by
  apply ext_holds
  intro _ _ _ _
  constructor <;> intro h _ σ <;>
    obtain ⟨_, _, first, second, heads, _, _, tail₁, tail₂, tails⟩ := h σ <;>
    exact ⟨_, _, second, first, heads, _, _, tail₂, tail₁, tails⟩

private theorem EqualityEvidence.flip {A B a b c d : Value n}
    (h : EqualityEvidence carrier A B a b c d p q) :
    EqualityEvidence (fun ρ x y => carrier ρ y x) B A c d a b q p := by
  cases h with
  | same forward backward => exact .same backward forward
  | neutral left right heads stored includes initial final sourceF sourceB targetF targetB =>
    exact .neutral right left heads.symm stored.flip (fun {_} ρ {_ _} h => includes ρ h)
      initial final sourceB sourceF targetB targetF

private theorem RelatedCandidate.flip_equality {A B a b c d : Value n} {R : RelatedCandidate A B}
    (s : R.holds id a c) (t : R.holds id b d) :
    (R.equality s t).flip = R.flip.equality s t :=
  ext_holds fun _ _ _ => ⟨EqualityEvidence.flip, EqualityEvidence.flip⟩

private theorem InterpretedAt.flip_with {A B : Value n} {R : RelatedCandidate A B}
    (h : InterpretedAt .standard level R)
    (lowerFlip : ∀ {m i}, i < level →
      ((universeCodeAt .standard i).relation (n := m)).flip = (universeCodeAt .standard i).relation) :
    InterpretedAt .standard level R.flip := by
  induction h with
  | nat => rw [RelatedCandidate.flip_nat]; exact .nat
  | atom => rw [RelatedCandidate.flip_atom]; exact .atom
  | trivial =>
    rw [show (RelatedCandidate.trivialType (n := _)).flip = .trivialType from
      RelatedCandidate.ext_holds fun _ _ _ => ⟨And.symm, And.symm⟩]
    exact .trivial
  | absurd =>
    rw [show (RelatedCandidate.absurd (n := _)).flip = .absurd from
      RelatedCandidate.ext_holds fun _ _ _ => ⟨And.symm, And.symm⟩]
    exact .absurd
  | unknown heads i j => rw [RelatedCandidate.flip_unknown]; exact .unknown heads.symm j i
  | sort below => rw [lowerFlip below]; exact .sort below
  | eq _ s t ih =>
    change InterpretedAt .standard _ (RelatedCandidate.equality _ s t).flip
    rw [RelatedCandidate.flip_equality]
    exact .eq ih s t
  | pi _ _ ih fibers =>
    rw [RelatedCandidate.flip_pi]
    exact .pi ih (fun h => fibers h)
  | sigma _ _ ih fibers =>
    rw [RelatedCandidate.flip_sigma]
    exact .sigma ih (fun h => fibers h)

private theorem universeCodeAt.flip_standard (level : Nat) :
    ∀ {n}, ((universeCodeAt .standard level).relation (n := n)).flip =
      (universeCodeAt .standard level).relation := by
  induction level using Nat.strongRecOn with
  | ind level ih =>
    intro n
    apply RelatedCandidate.ext_holds
    intro _ ρ a b
    change ((universeCodeAt .standard level).relation (n := n)).holds ρ b a ↔
      ((universeCodeAt .standard level).relation (n := n)).holds ρ a b
    rw [universeCodeAt_holds, universeCodeAt_holds]
    constructor <;> intro ⟨R, model⟩ <;> exact ⟨R.flip, InterpretedAt.flip_with model (fun lt => ih _ lt)⟩

theorem InterpretedAt.flip {A B : Value n} {R : RelatedCandidate A B}
    (h : InterpretedAt .standard level R) : InterpretedAt .standard level R.flip :=
  h.flip_with fun {_ i} _ => universeCodeAt.flip_standard i

/-- Transitivity is required in every scope in which the candidate is used. -/
def RelatedCandidate.Transitive {A B : Value n} (R : RelatedCandidate A B) : Prop :=
  ∀ {m} {ρ : Renaming n m} {x y z}, R.holds ρ x y → R.holds ρ y z → R.holds ρ x z

def RelatedCandidate.Symmetric {A B : Value n} (R : RelatedCandidate A B) : Prop :=
  ∀ {m} {ρ : Renaming n m} {x y}, R.holds ρ x y → R.holds ρ y x

def InterpretedAt.SharedMembership {A B : Value n} (level : Nat)
    (R : RelatedCandidate A B) : Prop :=
  ∀ {X Y : Value n} {S : RelatedCandidate X Y}, InterpretedAt .standard level S →
    A = X ∨ B = Y → ∀ {m} {ρ : Renaming n m} {x y}, R.holds ρ x y ↔ S.holds ρ x y

def InterpretedAt.Composable {A B : Value n} (level : Nat) (_ : RelatedCandidate A B) : Prop :=
  ∀ {C} {S : RelatedCandidate B C}, InterpretedAt .standard level S →
    ∃ T : RelatedCandidate A C, InterpretedAt .standard level T

private structure RelationLaws {A B : Value n} (level : Nat) (R : RelatedCandidate A B) : Prop where
  shared : InterpretedAt.SharedMembership level R
  transitive : R.Transitive
  compose : InterpretedAt.Composable level R

private theorem RelationLaws.symmetric {A B : Value n} {R : RelatedCandidate A B}
    (laws : RelationLaws level R) (model : InterpretedAt .standard level R) : R.Symmetric := by
  intro _ _ _ _ member
  obtain ⟨D, diagonal⟩ := laws.compose model.flip
  have atDiagonal := (laws.shared diagonal (.inl rfl)).mp member
  have atFlipped : D.flip.holds _ _ _ := atDiagonal
  rw [InterpretedAt.unique (InterpretedAt.flip diagonal) diagonal] at atFlipped
  exact (laws.shared diagonal (.inl rfl)).mpr atFlipped

private theorem RelationLaws.across {A B C : Value n} {R : RelatedCandidate A B}
    {S : RelatedCandidate B C} (laws : RelationLaws level R)
    (first : InterpretedAt .standard level R) (second : InterpretedAt .standard level S)
    {m} {ρ : Renaming n m} {x y} : R.holds ρ x y ↔ S.holds ρ x y := by
  have swap : R.holds ρ x y ↔ R.holds ρ y x := ⟨laws.symmetric first, laws.symmetric first⟩
  exact swap.trans (laws.shared (InterpretedAt.flip second) (.inr rfl))

private theorem RelatedCandidate.agrees_of_shared_type {A B X Y : Value n}
    (R : RelatedCandidate A B) (S : RelatedCandidate X Y) (shared : A = X ∨ B = Y) :
    Conversion.TypesAgree A X ∧ Conversion.TypesAgree B Y := by
  rcases shared with rfl | rfl
  · obtain ⟨_, _, source, _, _⟩ := R.typesAgree
    exact ⟨.refl source, R.typesAgree.symm.trans S.typesAgree⟩
  · obtain ⟨_, _, _, target, _⟩ := R.typesAgree
    exact ⟨R.typesAgree.trans S.typesAgree.symm, .refl target⟩

private theorem RelatedNaturals.trans {a b c : Value n}
    (first : RelatedNaturals a b) (second : RelatedNaturals b c) : RelatedNaturals a c := by
  induction first generalizing c with
  | zero => cases second; exact .zero
  | add1 _ ih => cases second with | add1 h => exact .add1 (ih h)
  | neutral h => cases second with | neutral k => exact .neutral (h.trans k)

private theorem RelatedAtoms.trans {a b c : Value n}
    (first : RelatedAtoms a b) (second : RelatedAtoms b c) : RelatedAtoms a c := by
  cases first with
  | quote => exact second
  | neutral h => cases second with | neutral k => exact .neutral (h.trans k)

private theorem RelatedNeutrals.trans {A B a b c : Value n}
    (first : RelatedNeutrals A B a b) (second : RelatedNeutrals A B b c) :
    RelatedNeutrals A B a c := by
  cases first with
  | neutral left _ h => cases second with | neutral _ right k => exact .neutral left right (h.trans k)

private theorem RelatedNeutrals.retype {A B X Y a b : Value n}
    (left : Conversion.TypesAgree X A) (right : Conversion.TypesAgree Y B)
    (member : RelatedNeutrals A B a b) : RelatedNeutrals X Y a b := by
  cases member with
  | neutral a b heads => exact .neutral (left.trans a) (right.trans b) heads

private theorem EqualityEvidence.trans {A B a b c d : Value n}
    (transitive : ∀ {m} {ρ : Renaming n m} {x y z},
      carrier ρ x y → carrier ρ y z → carrier ρ x z)
    (first : EqualityEvidence carrier A B a b c d p q)
    (second : EqualityEvidence carrier A B a b c d q r) :
    EqualityEvidence carrier A B a b c d p r := by
  cases first with
  | same forward backward =>
    cases second
    exact .same forward backward
  | neutral left _ heads stored includes initial final _ sourceBack _ targetBack =>
    cases second with
    | neutral _ right nextHeads next nextIncludes nextInitial nextFinal sourceForward _ targetForward _ =>
      refine .neutral left right (heads.trans nextHeads) (stored.comp next) ?_
        ⟨_, initial, nextInitial⟩ ⟨_, final, nextFinal⟩ sourceForward sourceBack targetForward targetBack
      intro _ ρ _ _ ⟨_, first, second⟩
      exact transitive (includes ρ first) (nextIncludes ρ second)

private theorem EqualityEvidence.retype {A B X Y a b c d a' b' c' d' : Value n}
    {R : RelatedCandidate A B} {S : RelatedCandidate X Y}
    (evidence : EqualityEvidence R.holds A B a b c d p q)
    (transitive : S.Transitive) (symmetric : S.Symmetric)
    (carry : ∀ {m} (ρ : Renaming n m) {x y}, R.holds ρ x y → S.holds ρ x y)
    (left : Conversion.TypesAgree (.eq X a' b') (.eq A a b))
    (right : Conversion.TypesAgree (.eq Y c' d') (.eq B c d))
    (s : R.holds id a c) (t : R.holds id b d)
    (s' : S.holds id a' c') (t' : S.holds id b' d')
    (start : S.holds id a' a) (finish : S.holds id b' b) :
    EqualityEvidence S.holds X Y a' b' c' d' p q := by
  have startR := transitive (symmetric (carry id s)) (transitive (symmetric start) s')
  have finishR := transitive (symmetric (carry id t)) (transitive (symmetric finish) t')
  cases evidence with
  | same forward backward =>
    exact .same (transitive start (transitive (carry id forward) finishR))
      (transitive finish (transitive (carry id backward) startR))
  | neutral oldLeft oldRight heads stored includes initial final sourceF sourceB targetF targetB =>
    exact .neutral (left.trans oldLeft) (right.trans oldRight) heads stored
      (fun {_} ρ {_ _} h => carry ρ (includes ρ h)) initial final
      (transitive start (carry id sourceF)) (transitive (carry id sourceB) startR)
      (transitive finish (carry id targetF)) (transitive (carry id targetB) finishR)

private theorem EqualityEvidence.holds_iff {A B X Y a b c d a' b' c' d' : Value n}
    {R : RelatedCandidate A B} {S : RelatedCandidate X Y}
    (s : R.holds id a c) (t : R.holds id b d) (s' : S.holds id a' c') (t' : S.holds id b' d')
    (shared : Value.eq A a b = .eq X a' b' ∨ Value.eq B c d = .eq Y c' d')
    (eqv : ∀ {m} (ρ : Renaming n m) x y, R.holds ρ x y ↔ S.holds ρ x y)
    (transitive : R.Transitive) (symmetric : R.Symmetric) :
    EqualityEvidence R.holds A B a b c d p q ↔ EqualityEvidence S.holds X Y a' b' c' d' p q := by
  obtain ⟨left, right⟩ := (R.equality s t).agrees_of_shared_type (S.equality s' t') shared
  have transS : S.Transitive := by
    intro _ ρ _ _ _ h k
    exact (eqv ρ _ _).mp (transitive ((eqv ρ _ _).mpr h) ((eqv ρ _ _).mpr k))
  have symS : S.Symmetric := by
    intro _ ρ _ _ h
    exact (eqv ρ _ _).mp (symmetric ((eqv ρ _ _).mpr h))
  have start : R.holds id a a' := by
    rcases shared with h | h
    · obtain ⟨_, rfl, _⟩ := Value.eq.inj h
      exact transitive s (symmetric s)
    · obtain ⟨_, rfl, _⟩ := Value.eq.inj h
      exact transitive s (symmetric ((eqv id _ _).mpr s'))
  have finish : R.holds id b b' := by
    rcases shared with h | h
    · obtain ⟨_, _, rfl⟩ := Value.eq.inj h
      exact transitive t (symmetric t)
    · obtain ⟨_, _, rfl⟩ := Value.eq.inj h
      exact transitive t (symmetric ((eqv id _ _).mpr t'))
  exact ⟨fun h => h.retype transS symS (fun {_} ρ {_ _} h => (eqv ρ _ _).mp h) left.symm right.symm
      s t s' t' ((eqv id _ _).mp (symmetric start)) ((eqv id _ _).mp (symmetric finish)),
    fun h => h.retype transitive symmetric (fun {_} ρ {_ _} h => (eqv ρ _ _).mpr h) left right
      s' t' s t start finish⟩

private theorem RelatedCandidate.equality_holds_iff {A B X Y a b c d a' b' c' d' : Value n}
    {R : RelatedCandidate A B} {S : RelatedCandidate X Y}
    (s : R.holds id a c) (t : R.holds id b d) (s' : S.holds id a' c') (t' : S.holds id b' d')
    (shared : Value.eq A a b = .eq X a' b' ∨ Value.eq B c d = .eq Y c' d')
    (eqv : ∀ {m} (ρ : Renaming n m) x y, R.holds ρ x y ↔ S.holds ρ x y)
    (transitive : R.Transitive) (symmetric : R.Symmetric)
    (ρ : Renaming n m) {p q : Value m} :
    (R.equality s t).holds ρ p q ↔ (S.equality s' t').holds ρ p q :=
  EqualityEvidence.holds_iff
    (R.relatedAfterRename ρ s) (R.relatedAfterRename ρ t)
    (S.relatedAfterRename ρ s') (S.relatedAfterRename ρ t')
    (shared.imp (congrArg (Value.rename ρ)) (congrArg (Value.rename ρ)))
    (fun σ x y => eqv (σ ∘ ρ) x y)
    (fun {_ _ _ _ _} => transitive) (fun {_ _ _ _} => symmetric)

private theorem RelatedCandidate.pi_holds_iff {A B X Y : Value n}
    {R : RelatedCandidate A B} {S : RelatedCandidate X Y}
    {F : RelatedClosureFamily R L M} {G : RelatedClosureFamily S N O}
    (domains : ∀ {m} (ρ : Renaming n m) a b, R.holds ρ a b ↔ S.holds ρ a b)
    (fibers : ∀ {m} {ρ : Renaming n m} {a b} (h : R.holds ρ a b) (k : S.holds ρ a b) {v w},
      (F.fiber h).relation.holds id v w ↔ (G.fiber k).relation.holds id v w)
    {m} {ρ : Renaming n m} {v w} :
    (R.pi F).holds ρ v w ↔ (S.pi G).holds ρ v w := by
  constructor
  · intro member _ σ a b args
    have prior := (domains (σ ∘ ρ) a b).mpr args
    obtain ⟨_, _, left, right, result⟩ := member σ prior
    exact ⟨_, _, left, right, (fibers prior args).mp result⟩
  · intro member _ σ a b args
    have revised := (domains (σ ∘ ρ) a b).mp args
    obtain ⟨_, _, left, right, result⟩ := member σ revised
    exact ⟨_, _, left, right, (fibers args revised).mpr result⟩

private theorem RelatedCandidate.sigma_holds_iff {A B X Y : Value n}
    {R : RelatedCandidate A B} {S : RelatedCandidate X Y}
    {F : RelatedClosureFamily R L M} {G : RelatedClosureFamily S N O}
    (domains : ∀ {m} (ρ : Renaming n m) a b, R.holds ρ a b ↔ S.holds ρ a b)
    (fibers : ∀ {m} {ρ : Renaming n m} {a b} (h : R.holds ρ a b) (k : S.holds ρ a b) {v w},
      (F.fiber h).relation.holds id v w ↔ (G.fiber k).relation.holds id v w)
    {m} {ρ : Renaming n m} {v w} :
    (R.sigma F).holds ρ v w ↔ (S.sigma G).holds ρ v w := by
  constructor
  · intro member _ σ
    obtain ⟨a, b, left, right, firsts, _, _, leftTail, rightTail, tails⟩ := member σ
    have revised := (domains (σ ∘ ρ) a b).mp firsts
    exact ⟨_, _, left, right, revised, _, _, leftTail, rightTail, (fibers firsts revised).mp tails⟩
  · intro member _ σ
    obtain ⟨a, b, left, right, firsts, _, _, leftTail, rightTail, tails⟩ := member σ
    have prior := (domains (σ ∘ ρ) a b).mpr firsts
    exact ⟨_, _, left, right, prior, _, _, leftTail, rightTail, (fibers prior firsts).mpr tails⟩

private theorem RelatedCandidate.pi_transitive {A B : Value n} {R : RelatedCandidate A B}
    {F : RelatedClosureFamily R L M}
    (diagonal : ∀ {m} {ρ : Renaming n m} {a b}, R.holds ρ a b → R.holds ρ b b)
    (model : ∀ {m} {ρ : Renaming n m} {a b} (h : R.holds ρ a b), InterpretedAt .standard level (F.fiber h).relation)
    (laws : ∀ {m} {ρ : Renaming n m} {a b} (h : R.holds ρ a b), RelationLaws level (F.fiber h).relation) :
    (R.pi F).Transitive := by
  intro _ _ _ _ _ first second _ σ _ _ args
  have self := diagonal args
  obtain ⟨_, _, left, middle₁, lhs⟩ := first σ args
  obtain ⟨_, _, middle₂, right, rhs⟩ := second σ self
  cases middle₁.deterministic middle₂
  have common := (F.rightApplies args).deterministic (F.rightApplies self)
  have joined := ((laws args).shared (model self) (.inr common)).mpr rhs
  exact ⟨_, _, left, right, (laws args).transitive lhs joined⟩

private theorem RelatedCandidate.sigma_transitive {A B : Value n} {R : RelatedCandidate A B}
    {F : RelatedClosureFamily R L M}
    (transitive : R.Transitive)
    (model : ∀ {m} {ρ : Renaming n m} {a b} (h : R.holds ρ a b), InterpretedAt .standard level (F.fiber h).relation)
    (laws : ∀ {m} {ρ : Renaming n m} {a b} (h : R.holds ρ a b), RelationLaws level (F.fiber h).relation) :
    (R.sigma F).Transitive := by
  intro _ _ _ _ _ first second _ σ
  obtain ⟨_, _, left, middle₁, heads₁, _, _, leftTail, midTail₁, lhs⟩ := first σ
  obtain ⟨_, _, middle₂, right, heads₂, _, _, midTail₂, rightTail, rhs⟩ := second σ
  cases middle₁.deterministic middle₂
  cases midTail₁.deterministic midTail₂
  have heads := transitive heads₁ heads₂
  have sameLeft := (F.leftApplies heads₁).deterministic (F.leftApplies heads)
  have sameRight := (F.rightApplies heads₂).deterministic (F.rightApplies heads)
  have leftMember := ((laws heads₁).shared (model heads) (.inl sameLeft)).mp lhs
  have rightMember := ((laws heads₂).shared (model heads) (.inr sameRight)).mp rhs
  exact ⟨_, _, left, right, heads, _, _, leftTail, rightTail, (laws heads).transitive leftMember rightMember⟩

theorem RelatedClosureFamily.of_outputs {A B : Value n} {R : RelatedCandidate A B}
    {L M : Closure n}
    (outputs : ∀ {m} {ρ : Renaming n m} {a b}, R.holds ρ a b →
      ∃ fiber : RelatedFiber m, AppliesClosure (L.rename ρ) a fiber.left ∧
        AppliesClosure (M.rename ρ) b fiber.right ∧ InterpretedAt .standard level fiber.relation) :
    ∃ F : RelatedClosureFamily R L M, ∀ {m} {ρ : Renaming n m} {a b} (h : R.holds ρ a b),
      InterpretedAt .standard level (F.fiber h).relation :=
  ⟨{ fiber := fun h => Classical.choose (outputs h)
     leftApplies := fun h => (Classical.choose_spec (outputs h)).1
     rightApplies := fun h => (Classical.choose_spec (outputs h)).2.1 },
    fun h => (Classical.choose_spec (outputs h)).2.2⟩

private theorem RelatedClosureFamily.compose {A B C : Value n}
    {R : RelatedCandidate A B} {S : RelatedCandidate B C} {T : RelatedCandidate A C}
    {F : RelatedClosureFamily R L M} {G : RelatedClosureFamily S M N}
    (shared : ∀ {m} {ρ : Renaming n m} {a b}, R.holds ρ a b ↔ T.holds ρ a b)
    (includeRight : ∀ {m} {ρ : Renaming n m} {a b}, R.holds ρ a b → S.holds ρ a b)
    (diagonal : ∀ {m} {ρ : Renaming n m} {a b}, R.holds ρ a b → R.holds ρ b b)
    (model : ∀ {m} {ρ : Renaming n m} {a b} (h : S.holds ρ a b), InterpretedAt .standard level (G.fiber h).relation)
    (compose : ∀ {m} {ρ : Renaming n m} {a b} (h : R.holds ρ a b),
      InterpretedAt.Composable level (F.fiber h).relation) :
    ∃ H : RelatedClosureFamily T L N, ∀ {m} {ρ : Renaming n m} {a b} (h : T.holds ρ a b),
      InterpretedAt .standard level (H.fiber h).relation := by
  apply RelatedClosureFamily.of_outputs
  intro _ _ _ _ h
  have source := shared.mpr h
  have target := includeRight (diagonal source)
  have common := (F.rightApplies source).deterministic (G.leftApplies target)
  have atFiber : InterpretedAt.Composable level (F.fiber source).relation := compose source
  unfold InterpretedAt.Composable at atFiber
  rw [common] at atFiber
  obtain ⟨fiber, interpreted⟩ := atFiber (model target)
  exact ⟨⟨_, _, fiber⟩, F.leftApplies source, G.rightApplies target, interpreted⟩

private theorem InterpretedAt.relationLaws {A B : Value n} {R : RelatedCandidate A B}
    (model : InterpretedAt .standard level R)
    (transLower : ∀ i, i < level → ∀ {m}, ((universeCodeAt .standard i).relation (n := m)).Transitive) :
    RelationLaws level R := by
  induction model with
  | nat =>
    refine ⟨?_, fun h k => RelatedNaturals.trans h k, ?_⟩
    · intro _ _ _ other shared _ _ _ _
      rcases shared with rfl | rfl <;> cases other <;> rfl
    · intro _ _ other
      cases other
      exact ⟨_, .nat⟩
  | atom =>
    refine ⟨?_, fun h k => RelatedAtoms.trans h k, ?_⟩
    · intro _ _ _ other shared _ _ _ _
      rcases shared with rfl | rfl <;> cases other <;> rfl
    · intro _ _ other
      cases other
      exact ⟨_, .atom⟩
  | trivial =>
    refine ⟨?_, fun h k => ⟨h.1, k.2⟩, ?_⟩
    · intro _ _ _ other shared _ _ _ _
      rcases shared with rfl | rfl <;> cases other <;> rfl
    · intro _ _ other
      cases other
      exact ⟨_, .trivial⟩
  | absurd =>
    refine ⟨?_, fun h k => ⟨h.1, k.2⟩, ?_⟩
    · intro _ _ _ other shared _ _ _ _
      rcases shared with rfl | rfl <;> cases other <;> rfl
    · intro _ _ other
      cases other
      exact ⟨_, .absurd⟩
  | unknown heads i j =>
    refine ⟨?_, fun h k => RelatedNeutrals.trans h k, ?_⟩
    · intro _ _ _ other shared _ ρ _ _
      cases other with
      | unknown newHeads _ _ =>
        obtain ⟨left, right⟩ := (RelatedCandidate.unknown heads i j).agrees_of_shared_type
          (RelatedCandidate.unknown newHeads _ _) shared
        exact ⟨RelatedNeutrals.retype (left.symm.rename ρ) (right.symm.rename ρ),
          RelatedNeutrals.retype (left.rename ρ) (right.rename ρ)⟩
      | _ => rcases shared with impossible | impossible <;> cases impossible
    · intro _ _ other
      cases other with
      | unknown next _ k => exact ⟨_, .unknown (heads.trans next) i k⟩
  | sort below =>
    refine ⟨?_, transLower _ below, ?_⟩
    · intro _ _ _ other shared _ _ _ _
      cases other with
      | sort _ => rcases shared with h | h <;> cases h <;> rfl
      | _ => rcases shared with impossible | impossible <;> cases impossible
    · intro _ _ other
      cases other
      exact ⟨_, .sort below⟩
  | @eq _ A B carrier a c b d domain initial final ih =>
    refine ⟨?_, fun h k => EqualityEvidence.trans (fun {_ _ _ _ _} => ih.transitive) h k, ?_⟩
    · intro _ _ _ other shared _ ρ _ _
      cases other with
      | eq newModel lhs rhs =>
        have domainEq := shared.imp (fun h => (Value.eq.inj h).1) (fun h => (Value.eq.inj h).1)
        exact RelatedCandidate.equality_holds_iff initial final lhs rhs shared
          (fun _ _ _ => ih.shared newModel domainEq) ih.transitive (ih.symmetric domain) ρ
      | _ => rcases shared with impossible | impossible <;> cases impossible
    · intro _ _ other
      cases other with
      | eq newModel lhs rhs =>
        obtain ⟨J, interpreted⟩ := ih.compose newModel
        have start := (ih.shared interpreted (.inl rfl)).mp
          (ih.transitive initial ((ih.across domain newModel).mpr lhs))
        have finish := (ih.shared interpreted (.inl rfl)).mp
          (ih.transitive final ((ih.across domain newModel).mpr rhs))
        exact ⟨_, .eq interpreted start finish⟩
  | @pi _ C D A B domain F modeled fibers ih ihFibers
  | @sigma _ C D A B domain F modeled fibers ih ihFibers =>
    have diagonal {m} {ρ : Renaming _ m} {a b} (h : domain.holds ρ a b) : domain.holds ρ b b :=
      ih.transitive (ih.symmetric modeled h) h
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ other shared _ _ _ _
      cases other
      all_goals try solve | rcases shared with impossible | impossible <;> cases impossible
      all_goals
        rename_i E K X Y revised G revisedModel revisedFibers
        have domains : A = X ∨ B = Y := by
          rcases shared with same | same
          · injection same with domainEq bodyEq
            exact .inl domainEq
          · injection same with domainEq bodyEq
            exact .inr domainEq
        first
        | apply RelatedCandidate.pi_holds_iff (fun _ _ _ => ih.shared revisedModel domains)
        | apply RelatedCandidate.sigma_holds_iff (fun _ _ _ => ih.shared revisedModel domains)
        intro _ ρ a b member alternate v w
        apply (ihFibers member).shared (revisedFibers alternate)
        rcases shared with same | same
        · injection same with domainEq bodyEq
          have applied : AppliesClosure (E.rename ρ) a (F.fiber member).left := by
            rw [← bodyEq]
            exact F.leftApplies member
          exact .inl (applied.deterministic (G.leftApplies alternate))
        · injection same with domainEq bodyEq
          have applied : AppliesClosure (K.rename ρ) b (F.fiber member).right := by
            rw [← bodyEq]
            exact F.rightApplies member
          exact .inr (applied.deterministic (G.rightApplies alternate))
    · first
      | exact RelatedCandidate.pi_transitive diagonal fibers ihFibers
      | exact RelatedCandidate.sigma_transitive ih.transitive fibers ihFibers
    · intro _ _ other
      cases other
      rename_i _ _ revised newModel G newFibers
      obtain ⟨T, joint⟩ := ih.compose newModel
      obtain ⟨H, related⟩ := RelatedClosureFamily.compose (F := F) (G := G)
        (fun {_ _ _ _} => ih.shared joint (.inl rfl))
        (fun {_ _ _ _} h => (ih.across modeled newModel).mp h) diagonal newFibers
        (fun h => (ihFibers h).compose)
      first
      | exact ⟨T.pi H, .pi joint related⟩
      | exact ⟨T.sigma H, .sigma joint related⟩

private theorem universeCodeAt.transitive_standard (level : Nat) :
    ∀ {n}, ((universeCodeAt .standard level).relation (n := n)).Transitive := by
  induction level using Nat.strongRecOn with
  | ind level ih =>
    intro n m ρ a b c left right
    obtain ⟨R, first⟩ := (universeCodeAt_holds .standard level ρ a b).mp left
    obtain ⟨S, second⟩ := (universeCodeAt_holds .standard level ρ b c).mp right
    exact (universeCodeAt_holds .standard level ρ a c).mpr
      ((InterpretedAt.relationLaws first ih).compose second)

private theorem InterpretedAt.laws {A B : Value n} {R : RelatedCandidate A B}
    (model : InterpretedAt .standard level R) : RelationLaws level R :=
  model.relationLaws fun i _ => universeCodeAt.transitive_standard i

theorem InterpretedAt.shared {A B : Value n} {R : RelatedCandidate A B}
    (model : InterpretedAt .standard level R) : InterpretedAt.SharedMembership level R :=
  model.laws.shared

theorem InterpretedAt.transitive {A B : Value n} {R : RelatedCandidate A B}
    (model : InterpretedAt .standard level R) : R.Transitive :=
  model.laws.transitive

theorem InterpretedAt.symmetric {A B : Value n} {R : RelatedCandidate A B}
    (model : InterpretedAt .standard level R) : R.Symmetric :=
  model.laws.symmetric model

theorem InterpretedAt.compose {A B : Value n} {R : RelatedCandidate A B}
    (model : InterpretedAt .standard level R) : InterpretedAt.Composable level R :=
  model.laws.compose

/-- Two interpretations can use independent level bounds. Raise both to
    their maximum before comparing membership. -/
theorem InterpretedAt.holds_iff_shared {A B X Y : Value n}
    {R : RelatedCandidate A B} {S : RelatedCandidate X Y}
    (left : InterpretedAt .standard i R) (right : InterpretedAt .standard j S)
    (shared : A = X ∨ B = Y) (ρ : Renaming n m) {x y} :
    R.holds ρ x y ↔ S.holds ρ x y :=
  (left.raise (Nat.le_max_left i j)).shared (right.raise (Nat.le_max_right i j)) shared

theorem InterpretedAt.holds_iff_composable {A B C : Value n}
    {R : RelatedCandidate A B} {S : RelatedCandidate B C}
    (left : InterpretedAt .standard i R) (right : InterpretedAt .standard j S)
    (ρ : Renaming n m) {x y} : R.holds ρ x y ↔ S.holds ρ x y :=
  (left.raise (Nat.le_max_left i j)).laws.across (left.raise (Nat.le_max_left i j))
    (right.raise (Nat.le_max_right i j))

/-- Either side of an interpretation determines its required level.
    Dependent binders share a fiber on the side with the common closure. -/
theorem InterpretedAt.at_level_of_shared_type {A B X Y : Value n}
    {R : RelatedCandidate A B} {S : RelatedCandidate X Y}
    (first : InterpretedAt .standard i R) (second : InterpretedAt .standard j S)
    (shared : A = X ∨ B = Y) : InterpretedAt .standard j R := by
  induction first generalizing j with
  | nat => exact .nat
  | atom => exact .atom
  | trivial => exact .trivial
  | absurd => exact .absurd
  | unknown heads leftLevel rightLevel => exact .unknown heads leftLevel rightLevel
  | sort _ =>
    cases second with
    | sort other =>
      rcases shared with same | same <;> cases same <;> exact .sort other
    | _ => rcases shared with impossible | impossible <;> cases impossible
  | eq _ initial final ih =>
    cases second with
    | eq other _ _ =>
      exact .eq (ih other (shared.imp (fun h => (Value.eq.inj h).1) (fun h => (Value.eq.inj h).1))) initial final
    | _ => rcases shared with impossible | impossible <;> cases impossible
  | @pi _ C D A B domain F modeled _ ih ihFibers
  | @sigma _ C D A B domain F modeled _ ih ihFibers =>
    cases second
    all_goals try solve | rcases shared with impossible | impossible <;> cases impossible
    all_goals
      rename_i E K X Y revised G revisedModel revisedFibers
      have domains : A = X ∨ B = Y := by
        rcases shared with same | same
        · injection same with domainEq _
          exact .inl domainEq
        · injection same with domainEq _
          exact .inr domainEq
      have lowered := ih revisedModel domains
      have loweredFibers {m} {ρ : Renaming _ m} {a b} (member : domain.holds ρ a b) :
          InterpretedAt .standard j (F.fiber member).relation := by
        have alternate := (InterpretedAt.holds_iff_shared modeled revisedModel domains ρ).mp member
        apply ihFibers member (revisedFibers alternate)
        rcases shared with same | same
        · injection same with _ bodyEq
          have applied : AppliesClosure (E.rename ρ) a (F.fiber member).left := by
            rw [← bodyEq]
            exact F.leftApplies member
          exact .inl (applied.deterministic (G.leftApplies alternate))
        · injection same with _ bodyEq
          have applied : AppliesClosure (K.rename ρ) b (F.fiber member).right := by
            rw [← bodyEq]
            exact F.rightApplies member
          exact .inr (applied.deterministic (G.rightApplies alternate))
      first
      | exact .pi lowered loweredFibers
      | exact .sigma lowered loweredFibers

/-- Composition through an interpreted intermediate type can retain the
    level of the first interpretation. -/
theorem InterpretedAt.compose_at_left_level {A B C : Value n}
    {R : RelatedCandidate A B} {S : RelatedCandidate B C}
    (first : InterpretedAt .standard i R) (second : InterpretedAt .standard j S) :
    ∃ T : RelatedCandidate A C, InterpretedAt .standard i T := by
  obtain ⟨T, model⟩ := InterpretedAt.compose (first.raise (Nat.le_max_left i j)) (second.raise (Nat.le_max_right i j))
  exact ⟨T, InterpretedAt.at_level_of_shared_type model first (.inl rfl)⟩

end Tartlet.Proofs
