import Tartlet.Proofs.Universes

/-!
# Interpretation of equality proofs

For reflexivity the relation records crossed pairs of endpoints. For a
blocked proof it records the carrier and endpoints of the saved annotation,
since evaluation of transport uses that annotation. The stored carrier is
included in the expected relation at every later renaming.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

theorem RelatedReadBack.symm {A B a b : Value n} (agree : RelatedReadBack A B a b) :
    RelatedReadBack B A b a := by
  obtain ⟨_, _, left, right, equal⟩ := agree
  exact ⟨_, _, right, left, equal.symm⟩

theorem RelatedReadBack.trans {A B C a b c : Value n} (first : RelatedReadBack A B a b)
    (second : RelatedReadBack B C b c) : RelatedReadBack A C a c := by
  obtain ⟨_, _, left, firstMiddle, firstEqual⟩ := first
  obtain ⟨_, _, secondMiddle, right, secondEqual⟩ := second
  cases firstMiddle.deterministic secondMiddle
  exact ⟨_, _, left, right, firstEqual.trans secondEqual⟩

theorem NeutralsAgree.replace {left right : Neutral n} {F G a b : TypedValue n} {i j : Nat}
    (proofs : NeutralsAgree left right) (motives : RelatedReadBack F.type G.type F.value G.value)
    (bases : RelatedReadBack a.type b.type a.value b.value) :
    NeutralsAgree (.replace left F a i) (.replace right G b j) := by
  obtain ⟨_, _, leftProof, rightProof, proofEq⟩ := proofs
  obtain ⟨_, _, leftMotive, rightMotive, motiveEq⟩ := motives
  obtain ⟨_, _, leftBase, rightBase, baseEq⟩ := bases
  exact ⟨_, _, .replace i leftProof leftMotive leftBase, .replace j rightProof rightMotive rightBase,
    proofEq.replace motiveEq baseEq⟩

theorem NeutralsAgree.indAbsurd {left right : Neutral n} {A B : TypedValue n} {i j : Nat}
    (leftProof : ReadsNeutral left leftTerm) (rightProof : ReadsNeutral right rightTerm)
    (types : RelatedReadBack A.type B.type A.value B.value) :
    NeutralsAgree (.indAbsurd left A i) (.indAbsurd right B j) := by
  obtain ⟨_, _, leftType, rightType, typeEq⟩ := types
  exact ⟨_, _, .indAbsurd i leftProof leftType, .indAbsurd j rightProof rightType,
    (NormalEq.absurdAnnotation leftTerm rightTerm).indAbsurd typeEq⟩

inductive EqualityEvidence (carrier : {m : Nat} → Renaming n m → Value m → Value m → Prop)
    (A B a b c d : Value n) : Value n → Value n → Prop where
  | same (forward : carrier id a d) (backward : carrier id b c) :
      EqualityEvidence carrier A B a b c d .same .same
  | neutral {X Y l r l' r' : Value n} {p q : Neutral n}
      (leftType : Conversion.TypesAgree (.eq A a b) (.eq X l r))
      (rightType : Conversion.TypesAgree (.eq B c d) (.eq Y l' r'))
      (heads : NeutralsAgree p q)
      (stored : RelatedCandidate X Y)
      (includes : ∀ {m} (ρ : Renaming n m) {u v}, stored.holds ρ u v → carrier ρ u v)
      (initial : stored.holds id l l') (final : stored.holds id r r')
      (sourceForward : carrier id a l') (sourceBackward : carrier id l c)
      (targetForward : carrier id b r') (targetBackward : carrier id r d) :
      EqualityEvidence carrier A B a b c d (.neutral (.eq X l r) p) (.neutral (.eq Y l' r') q)

theorem EqualityEvidence.rename {A B a b c d : Value n}
    (evidence : EqualityEvidence carrier A B a b c d p q) (σ : Renaming n m)
    (carrierRenames : ∀ {j k} {ρ : Renaming n j} (τ : Renaming j k) {u v : Value j},
      carrier ρ u v → carrier (τ ∘ ρ) (u.rename τ) (v.rename τ)) :
    EqualityEvidence (fun ρ => carrier (ρ ∘ σ))
      (A.rename σ) (B.rename σ) (a.rename σ) (b.rename σ) (c.rename σ) (d.rename σ)
      (p.rename σ) (q.rename σ) := by
  cases evidence with
  | same forward backward =>
    exact .same (carrierRenames σ forward) (carrierRenames σ backward)
  | neutral leftType rightType heads stored includes initial final sourceF sourceB targetF targetB =>
    exact .neutral (leftType.rename σ) (rightType.rename σ) (heads.rename σ) (stored.reindex σ)
      (fun {_} ρ {_ _} member => includes (ρ ∘ σ) member)
      (stored.relatedAfterRename σ initial) (stored.relatedAfterRename σ final)
      (carrierRenames σ sourceF) (carrierRenames σ sourceB)
      (carrierRenames σ targetF) (carrierRenames σ targetB)

theorem EqualityEvidence.reify {A B a b c d : Value n}
    (evidence : EqualityEvidence carrier A B a b c d p q) :
    RelatedReadBack (.eq A a b) (.eq B c d) p q := by
  cases evidence with
  | same => exact ⟨.same, .same, .same, .same, NormalEq.refl .same⟩
  | neutral _ _ heads _ _ _ _ _ _ _ _ =>
    obtain ⟨_, _, left, right, equal⟩ := heads
    exact ⟨_, _, .neutral trivial left, .neutral trivial right, equal⟩

private theorem equalityTypesAgree {A B a b c d : Value n} (carrier : RelatedCandidate A B)
    (initial : carrier.holds id a c) (final : carrier.holds id b d) :
    Conversion.TypesAgree (.eq A a b) (.eq B c d) := by
  obtain ⟨_, _, leftCarrier, rightCarrier, carriers⟩ := carrier.typesAgree
  obtain ⟨_, _, leftInitial, rightInitial, starts⟩ := carrier.reifyAtIdentity initial
  obtain ⟨_, _, leftFinal, rightFinal, finishes⟩ := carrier.reifyAtIdentity final
  exact ⟨_, _, .eq leftCarrier leftInitial leftFinal, .eq rightCarrier rightInitial rightFinal,
    carriers.eq starts finishes⟩

def RelatedCandidate.equality {A B a b c d : Value n} (carrier : RelatedCandidate A B)
    (initial : carrier.holds id a c) (final : carrier.holds id b d) :
    RelatedCandidate (.eq A a b) (.eq B c d) where
  holds := fun ρ => EqualityEvidence (fun σ => carrier.holds (σ ∘ ρ))
    (A.rename ρ) (B.rename ρ) (a.rename ρ) (b.rename ρ) (c.rename ρ) (d.rename ρ)
  rename := by
    intro _ _ _ σ _ _ evidence
    have renamed := evidence.rename σ (fun {_ _ _} τ {_ _} member => carrier.rename τ member)
    simp only [Value.rename_comp] at renamed
    exact renamed
  reflect := by
    intro _ ρ _ _ heads
    obtain ⟨_, _, leftRead, rightRead, _⟩ := (equalityTypesAgree carrier initial final).rename ρ
    have initial' := carrier.relatedAfterRename ρ initial
    have final' := carrier.relatedAfterRename ρ final
    exact .neutral (.refl leftRead) (.refl rightRead) heads (carrier.reindex ρ)
      (fun {_} _ {_ _} member => member) initial' final' initial' initial' final' final'
  reify := by
    intro _ _ _ _ evidence
    exact evidence.reify
  typesAgree := equalityTypesAgree carrier initial final

/-- Equality proofs in the universe hierarchy use the same interpretation
    in every scope. -/
def EqualityInterpretation.standard : EqualityInterpretation where
  relation := fun carrier initial final => carrier.equality initial final
  reindex := by
    intros
    apply RelatedCandidate.ext_holds
    intro _ _ _ _
    simp only [RelatedCandidate.equality, RelatedCandidate.reindex, Value.rename_comp]
    rfl

/-- A related pair of reflexivity values gives agreement between the
    expected endpoints on each side. -/
theorem RelatedCandidate.equality_same_agrees {A B a b c d : Value n} (carrier : RelatedCandidate A B)
    (initial : carrier.holds id a c) (final : carrier.holds id b d)
    (evidence : (carrier.equality initial final).holds id .same .same) :
    Conversion.ValuesAgree A a b ∧ Conversion.ValuesAgree B c d := by
  change EqualityEvidence carrier.holds (A.rename id) (B.rename id)
    (a.rename id) (b.rename id) (c.rename id) (d.rename id) .same .same at evidence
  simp only [Value.rename_id] at evidence
  cases evidence with
  | same crossed _ =>
    have forward := carrier.reifyAtIdentity crossed
    exact ⟨forward.trans (carrier.reifyAtIdentity final).symm,
      (carrier.reifyAtIdentity initial).symm.trans forward⟩

end Tartlet.Proofs
