import Tartlet.Proofs.Conversion

/-!
# Semantic logical relation

Related values can be read back to equivalent normal forms. The relation
is indexed by renamings into larger scopes, which lets function read-back
apply a value to a fresh neutral without assuming evaluation terminates
on arbitrary values.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

/-- Agreement of the blocked computations reconstructed by neutral read-back. -/
def NeutralsAgree (left right : Neutral n) : Prop :=
  ∃ leftTerm rightTerm, ReadsNeutral left leftTerm ∧ ReadsNeutral right rightTerm ∧ NormalEq leftTerm rightTerm

theorem NeutralsAgree.var (slot : Fin n) : NeutralsAgree (.var slot) (.var slot) :=
  ⟨.var slot, .var slot, .var slot, .var slot, NormalEq.refl _⟩

theorem NeutralsAgree.refl {neutral : Neutral n} (read : ReadsNeutral neutral term) :
    NeutralsAgree neutral neutral :=
  ⟨term, term, read, read, NormalEq.refl term⟩

theorem NeutralsAgree.symm {left right : Neutral n} (agree : NeutralsAgree left right) :
    NeutralsAgree right left := by
  obtain ⟨_, _, leftRead, rightRead, equal⟩ := agree
  exact ⟨_, _, rightRead, leftRead, equal.symm⟩

theorem NeutralsAgree.trans {left middle right : Neutral n} (first : NeutralsAgree left middle)
    (second : NeutralsAgree middle right) : NeutralsAgree left right := by
  obtain ⟨_, _, leftRead, firstMiddle, firstEqual⟩ := first
  obtain ⟨_, _, secondMiddle, rightRead, secondEqual⟩ := second
  cases firstMiddle.deterministic secondMiddle
  exact ⟨_, _, leftRead, rightRead, firstEqual.trans secondEqual⟩

theorem NeutralsAgree.rename {left right : Neutral n} (agree : NeutralsAgree left right)
    (ρ : Renaming n m) : NeutralsAgree (left.rename ρ) (right.rename ρ) := by
  obtain ⟨_, _, leftRead, rightRead, equal⟩ := agree
  exact ⟨_, _, leftRead.rename ρ, rightRead.rename ρ, equal.rename ρ⟩

/-- Read-back agreement at a pair of possibly different semantic types. -/
def RelatedReadBack (leftType rightType left right : Value n) : Prop :=
  ∃ leftTerm rightTerm, ReadsTerm leftType left leftTerm ∧ ReadsTerm rightType right rightTerm ∧
    NormalEq leftTerm rightTerm

theorem NeutralsAgree.app {left right : Neutral n} {argument otherArgument : TypedValue n}
    (functions : NeutralsAgree left right)
    (arguments : RelatedReadBack argument.type otherArgument.type argument.value otherArgument.value) :
    NeutralsAgree (.app left argument) (.app right otherArgument) := by
  obtain ⟨_, _, leftFunction, rightFunction, sameFunctions⟩ := functions
  obtain ⟨_, _, leftArgument, rightArgument, sameArguments⟩ := arguments
  exact ⟨_, _, .app leftFunction leftArgument, .app rightFunction rightArgument,
    sameFunctions.app sameArguments⟩

/-- A relation for a pair of types. Reflection includes blocked values.
    Read-back extracts equivalent syntax from every related pair. -/
-- ANCHOR: RelatedCandidate
structure RelatedCandidate {n : Nat} (leftType rightType : Value n) where
  holds : {m : Nat} → Renaming n m → Value m → Value m → Prop
  rename : ∀ {m k} {ρ : Renaming n m} (σ : Renaming m k) {left right},
    holds ρ left right → holds (σ ∘ ρ) (left.rename σ) (right.rename σ)
  reflect : ∀ {m} (ρ : Renaming n m) {left right},
    NeutralsAgree left right →
    holds ρ (.neutral (leftType.rename ρ) left)
      (.neutral (rightType.rename ρ) right)
  reify : ∀ {m} {ρ : Renaming n m} {left right},
    holds ρ left right →
    RelatedReadBack (leftType.rename ρ) (rightType.rename ρ) left right
  typesAgree : Conversion.TypesAgree leftType rightType
-- ANCHOR_END: RelatedCandidate

namespace RelatedCandidate

theorem ext_holds {leftType rightType : Value n} {first second : RelatedCandidate leftType rightType}
    (equal : ∀ {m} (ρ : Renaming n m) left right, first.holds ρ left right ↔ second.holds ρ left right) :
    first = second := by
  have same : @first.holds = @second.holds := by
    funext _ ρ left right
    exact propext (equal ρ left right)
  cases first
  cases second
  cases same
  rfl

/-- Use the same relation in the scope reached by a renaming. A later
    renaming acts via composition with the original one. -/
def reindex {leftType rightType : Value n} (candidate : RelatedCandidate leftType rightType)
    (ρ : Renaming n m) : RelatedCandidate (leftType.rename ρ) (rightType.rename ρ) where
  holds := fun σ => candidate.holds (σ ∘ ρ)
  rename := by
    intro _ _ _ τ _ _ related
    exact candidate.rename τ related
  reflect := by
    intro _ σ _ _ agree
    simpa only [Value.rename_comp] using candidate.reflect (σ ∘ ρ) agree
  reify := by
    intro _ σ _ _ related
    simpa only [Value.rename_comp] using candidate.reify related
  typesAgree := candidate.typesAgree.rename ρ

theorem reifyAtIdentity {leftType rightType : Value n} (candidate : RelatedCandidate leftType rightType)
    (related : candidate.holds id left right) : RelatedReadBack leftType rightType left right := by
  simpa only [Value.rename_id] using candidate.reify related

theorem reflectAtIdentity {leftType rightType : Value n} (candidate : RelatedCandidate leftType rightType)
    (agree : NeutralsAgree left right) :
    candidate.holds id (.neutral leftType left) (.neutral rightType right) := by
  simpa only [Value.rename_id] using candidate.reflect id agree

theorem fresh {leftType rightType : Value n} (candidate : RelatedCandidate leftType rightType)
    (ρ : Renaming n m) :
    candidate.holds (Fin.succ ∘ ρ) (leftType.rename ρ).freshNeutral (rightType.rename ρ).freshNeutral := by
  simpa only [Value.freshNeutral, Value.weaken, Value.rename_comp] using
    candidate.reflect (Fin.succ ∘ ρ) (NeutralsAgree.var 0)

theorem relatedAfterRename {leftType rightType : Value n} (candidate : RelatedCandidate leftType rightType)
    (ρ : Renaming n m) (related : candidate.holds id left right) :
    (candidate.reindex ρ).holds id (left.rename ρ) (right.rename ρ) :=
  candidate.rename ρ related

end RelatedCandidate

/-- Related natural numbers have the same constructor shape, or are
    blocked at equivalent neutral computations. -/
inductive RelatedNaturals : Value n → Value n → Prop where
  | zero : RelatedNaturals .zero .zero
  | add1 (predecessors : RelatedNaturals left right) : RelatedNaturals (.add1 left) (.add1 right)
  | neutral (agree : NeutralsAgree left right) : RelatedNaturals (.neutral .nat left) (.neutral .nat right)

theorem RelatedNaturals.rename {left right : Value n} (related : RelatedNaturals left right)
    (ρ : Renaming n m) : RelatedNaturals (left.rename ρ) (right.rename ρ) :=
  match related with
  | .zero => .zero
  | .add1 predecessors => .add1 (predecessors.rename ρ)
  | .neutral agree => .neutral (agree.rename ρ)
termination_by structural related

theorem RelatedNaturals.reify {left right : Value n} (related : RelatedNaturals left right) :
    RelatedReadBack .nat .nat left right := by
  induction related with
  | zero => exact ⟨.zero, .zero, .zero, .zero, NormalEq.refl _⟩
  | add1 _ ih =>
    obtain ⟨_, _, leftRead, rightRead, equal⟩ := ih
    exact ⟨_, _, .add1 leftRead, .add1 rightRead, equal⟩
  | neutral agree =>
    obtain ⟨_, _, leftRead, rightRead, equal⟩ := agree
    exact ⟨_, _, .neutral trivial leftRead, .neutral trivial rightRead, equal⟩

def RelatedCandidate.nat : RelatedCandidate (.nat : Value n) .nat where
  holds := fun _ => RelatedNaturals
  rename := by
    intro _ _ _ ρ _ _ related
    exact related.rename ρ
  reflect := by
    intro _ _ _ _ agree
    exact .neutral agree
  reify := RelatedNaturals.reify
  typesAgree := Conversion.TypesAgree.refl .nat

/-- The output types of an application and a relation for their inhabitants. -/
structure RelatedFiber (n : Nat) where
  left : Value n
  right : Value n
  relation : RelatedCandidate left right

/-- Applying two dependent codomains to related arguments yields a pair
    of related types in the same ambient scope as the arguments. -/
structure RelatedClosureFamily {n : Nat} {leftType rightType : Value n}
    (domain : RelatedCandidate leftType rightType) (left right : Closure n) where
  fiber : ∀ {m} {ρ : Renaming n m} {leftArgument rightArgument},
    domain.holds ρ leftArgument rightArgument → RelatedFiber m
  leftApplies : ∀ {m} {ρ : Renaming n m} {leftArgument rightArgument}
      (related : domain.holds ρ leftArgument rightArgument),
    AppliesClosure (left.rename ρ) leftArgument (fiber related).left
  rightApplies : ∀ {m} {ρ : Renaming n m} {leftArgument rightArgument}
      (related : domain.holds ρ leftArgument rightArgument),
    AppliesClosure (right.rename ρ) rightArgument (fiber related).right

theorem RelatedClosureFamily.ext_fiber {leftType rightType : Value n}
    {domain : RelatedCandidate leftType rightType} {left right : Closure n}
    {first second : RelatedClosureFamily domain left right}
    (equal : ∀ {m} {ρ : Renaming n m} {a b} (related : domain.holds ρ a b),
      first.fiber related = second.fiber related) :
    first = second := by
  have same : @first.fiber = @second.fiber := by
    funext _ _ _ _ related
    exact equal related
  cases first
  cases second
  cases same
  rfl

def RelatedClosureFamily.reindex {leftType rightType : Value n}
    {domain : RelatedCandidate leftType rightType} {left right : Closure n}
    (family : RelatedClosureFamily domain left right) (ρ : Renaming n m) :
    RelatedClosureFamily (domain.reindex ρ) (left.rename ρ) (right.rename ρ) where
  fiber := fun related => family.fiber related
  leftApplies := by
    intro _ _ _ _ related
    simpa only [Closure.rename_comp] using family.leftApplies related
  rightApplies := by
    intro _ _ _ _ related
    simpa only [Closure.rename_comp] using family.rightApplies related

private def RelatedClosureFamily.functions {leftType rightType : Value n}
    {domain : RelatedCandidate leftType rightType} {leftClosure rightClosure : Closure n}
    (family : RelatedClosureFamily domain leftClosure rightClosure)
    (ρ : Renaming n m) (left right : Value m) : Prop :=
  ∀ {k} (σ : Renaming m k) {leftArgument rightArgument}
      (related : domain.holds (σ ∘ ρ) leftArgument rightArgument),
    ∃ leftResult rightResult,
      Applies (left.rename σ) leftArgument leftResult ∧
      Applies (right.rename σ) rightArgument rightResult ∧
      (family.fiber related).relation.holds id leftResult rightResult

/-- Related functions send related arguments to related results. Read-back
    tests the functions at a fresh variable. Reflection first reads back
    the argument and extends the blocked application. -/
def RelatedCandidate.pi {leftType rightType : Value n} (domain : RelatedCandidate leftType rightType)
    {leftClosure rightClosure : Closure n} (family : RelatedClosureFamily domain leftClosure rightClosure) :
    RelatedCandidate (.pi leftType leftClosure) (.pi rightType rightClosure) where
  holds := family.functions
  rename := by
    intro m k ρ σ left right related j τ leftArgument rightArgument arguments
    simpa only [Value.rename_comp] using related (τ ∘ σ) arguments
  reflect := by
    intro m ρ left right heads k σ leftArgument rightArgument arguments
    have applications := (heads.rename σ).app
      (argument := ⟨leftType.rename (σ ∘ ρ), leftArgument⟩)
      (otherArgument := ⟨rightType.rename (σ ∘ ρ), rightArgument⟩) (domain.reify arguments)
    simp only [Value.rename, Value.rename_comp, Closure.rename_comp]
    refine ⟨_, _, .neutral ?_, .neutral ?_, (family.fiber arguments).relation.reflectAtIdentity applications⟩
    · exact family.leftApplies arguments
    · exact family.rightApplies arguments
  reify := by
    intro m ρ left right related
    let fresh := domain.fresh ρ
    obtain ⟨_, _, leftApplied, rightApplied, results⟩ := related Fin.succ fresh
    obtain ⟨_, _, leftBody, rightBody, bodies⟩ := (family.fiber fresh).relation.reifyAtIdentity results
    have leftTypeApplied := family.leftApplies fresh
    have rightTypeApplied := family.rightApplies fresh
    rw [← Closure.rename_comp] at leftTypeApplied rightTypeApplied
    exact ⟨_, _, .lam leftTypeApplied leftApplied leftBody, .lam rightTypeApplied rightApplied rightBody,
      bodies.lam⟩
  typesAgree := by
    have fresh : domain.holds Fin.succ leftType.freshNeutral rightType.freshNeutral := by
      simpa only [Value.rename_id, Function.comp_id] using domain.fresh (id : Renaming n n)
    have domainAgreement := domain.typesAgree
    obtain ⟨_, _, leftDomain, rightDomain, domains⟩ := domainAgreement
    obtain ⟨_, _, leftBody, rightBody, bodies⟩ := (family.fiber fresh).relation.typesAgree
    have leftApplied := family.leftApplies fresh
    have rightApplied := family.rightApplies fresh
    exact ⟨_, _, .pi leftDomain leftApplied leftBody, .pi rightDomain rightApplied rightBody,
      domains.pi bodies⟩

theorem NeutralsAgree.car {left right : Neutral n} (agree : NeutralsAgree left right) :
    NeutralsAgree (.car left) (.car right) := by
  obtain ⟨_, _, leftRead, rightRead, equal⟩ := agree
  exact ⟨_, _, .car leftRead, .car rightRead, equal.car⟩

theorem NeutralsAgree.cdr {left right : Neutral n} (agree : NeutralsAgree left right) :
    NeutralsAgree (.cdr left) (.cdr right) := by
  obtain ⟨_, _, leftRead, rightRead, equal⟩ := agree
  exact ⟨_, _, .cdr leftRead, .cdr rightRead, equal.cdr⟩

private def RelatedClosureFamily.pairs {leftType rightType : Value n}
    {domain : RelatedCandidate leftType rightType} {leftClosure rightClosure : Closure n}
    (family : RelatedClosureFamily domain leftClosure rightClosure)
    (ρ : Renaming n m) (left right : Value m) : Prop :=
  ∀ {k} (σ : Renaming m k),
    ∃ leftFirst rightFirst,
      ProjectsFirst (left.rename σ) leftFirst ∧ ProjectsFirst (right.rename σ) rightFirst ∧
      ∃ firsts : domain.holds (σ ∘ ρ) leftFirst rightFirst,
        ∃ leftSecond rightSecond,
          ProjectsSecond (left.rename σ) leftSecond ∧ ProjectsSecond (right.rename σ) rightSecond ∧
          (family.fiber firsts).relation.holds id leftSecond rightSecond

/-- Related pairs have related first projections. The first projections
    determine the fiber in which the second projections are related. -/
def RelatedCandidate.sigma {leftType rightType : Value n} (domain : RelatedCandidate leftType rightType)
    {leftClosure rightClosure : Closure n} (family : RelatedClosureFamily domain leftClosure rightClosure) :
    RelatedCandidate (.sigma leftType leftClosure) (.sigma rightType rightClosure) where
  holds := family.pairs
  rename := by
    intro m k ρ σ left right related j τ
    obtain ⟨_, _, leftFirst, rightFirst, firsts, _, _, leftSecond, rightSecond, seconds⟩ :=
      related (τ ∘ σ)
    refine ⟨_, _, ?_, ?_, firsts, _, _, ?_, ?_, seconds⟩
    · simpa only [Value.rename_comp] using leftFirst
    · simpa only [Value.rename_comp] using rightFirst
    · simpa only [Value.rename_comp] using leftSecond
    · simpa only [Value.rename_comp] using rightSecond
  reflect := by
    intro m ρ left right heads k σ
    have renamed := heads.rename σ
    have firsts := domain.reflect (σ ∘ ρ) renamed.car
    simp only [Value.rename, Value.rename_comp, Closure.rename_comp]
    exact ⟨_, _, .neutral, .neutral, firsts, _, _, .neutral (family.leftApplies firsts),
      .neutral (family.rightApplies firsts), (family.fiber firsts).relation.reflectAtIdentity renamed.cdr⟩
  reify := by
    intro m ρ left right related
    obtain ⟨_, _, leftFirst, rightFirst, firsts, _, _, leftSecond, rightSecond, seconds⟩ :=
      related (id : Renaming m m)
    obtain ⟨_, _, leftFirstRead, rightFirstRead, firstsAgree⟩ := domain.reify firsts
    obtain ⟨_, _, leftSecondRead, rightSecondRead, secondsAgree⟩ :=
      (family.fiber firsts).relation.reifyAtIdentity seconds
    have leftType := family.leftApplies firsts
    have rightType := family.rightApplies firsts
    rw [Value.rename_id] at leftFirst rightFirst leftSecond rightSecond
    exact ⟨_, _, .pair leftFirst leftType leftSecond leftFirstRead leftSecondRead,
      .pair rightFirst rightType rightSecond rightFirstRead rightSecondRead, firstsAgree.cons secondsAgree⟩
  typesAgree := by
    have fresh : domain.holds Fin.succ leftType.freshNeutral rightType.freshNeutral := by
      simpa only [Value.rename_id, Function.comp_id] using domain.fresh (id : Renaming n n)
    obtain ⟨_, _, leftDomain, rightDomain, domains⟩ := domain.typesAgree
    obtain ⟨_, _, leftBody, rightBody, bodies⟩ := (family.fiber fresh).relation.typesAgree
    exact ⟨_, _, .sigma leftDomain (family.leftApplies fresh) leftBody,
      .sigma rightDomain (family.rightApplies fresh) rightBody, domains.sigma bodies⟩

/-- Atom inhabitants are equal quoted symbols or equivalent blocked atoms. -/
inductive RelatedAtoms : Value n → Value n → Prop where
  | quote (symbol : String) : RelatedAtoms (.quote symbol) (.quote symbol)
  | neutral (agree : NeutralsAgree left right) : RelatedAtoms (.neutral .atom left) (.neutral .atom right)

def RelatedCandidate.atom : RelatedCandidate (.atom : Value n) .atom where
  holds := fun _ => RelatedAtoms
  rename := by
    intro _ _ _ ρ _ _ related
    cases related with
    | quote symbol => exact .quote symbol
    | neutral agree => exact .neutral (agree.rename ρ)
  reflect := by
    intro _ _ _ _ agree
    exact .neutral agree
  reify := by
    intro _ _ _ _ related
    cases related with
    | quote symbol => exact ⟨.quote symbol, .quote symbol, .quote symbol, .quote symbol, NormalEq.refl _⟩
    | neutral agree =>
      obtain ⟨_, _, left, right, equal⟩ := agree
      exact ⟨_, _, .neutral trivial left, .neutral trivial right, equal⟩
  typesAgree := Conversion.TypesAgree.refl .atom

/-- The inhabitants of `Trivial` admitted by the relation. -/
inductive TrivialInhabitant : Value n → Prop where
  | sole : TrivialInhabitant .sole
  | neutral (read : ReadsNeutral neutral term) : TrivialInhabitant (.neutral .trivial neutral)

theorem TrivialInhabitant.rename {value : Value n} (inhabits : TrivialInhabitant value)
    (ρ : Renaming n m) : TrivialInhabitant (value.rename ρ) := by
  cases inhabits with
  | sole => exact .sole
  | neutral read => exact .neutral (read.rename ρ)

def RelatedCandidate.trivialType : RelatedCandidate (.trivial : Value n) .trivial where
  holds := fun _ left right => TrivialInhabitant left ∧ TrivialInhabitant right
  rename := by
    intro _ _ _ ρ _ _ related
    exact ⟨related.1.rename ρ, related.2.rename ρ⟩
  reflect := by
    intro _ _ _ _ agree
    obtain ⟨_, _, left, right, _⟩ := agree
    exact ⟨.neutral left, .neutral right⟩
  reify := by
    intro _ _ left right _
    exact ⟨.sole, .sole, .sole left, .sole right, NormalEq.refl _⟩
  typesAgree := Conversion.TypesAgree.refl .trivial

/-- An empty-type inhabitant can only be a blocked computation. -/
inductive AbsurdInhabitant : Value n → Prop where
  | neutral (read : ReadsNeutral neutral term) : AbsurdInhabitant (.neutral .absurd neutral)

theorem AbsurdInhabitant.rename {value : Value n} (inhabits : AbsurdInhabitant value)
    (ρ : Renaming n m) : AbsurdInhabitant (value.rename ρ) := by
  cases inhabits with
  | neutral read => exact .neutral (read.rename ρ)

def RelatedCandidate.absurd : RelatedCandidate (.absurd : Value n) .absurd where
  holds := fun _ left right => AbsurdInhabitant left ∧ AbsurdInhabitant right
  rename := by
    intro _ _ _ ρ _ _ related
    exact ⟨related.1.rename ρ, related.2.rename ρ⟩
  reflect := by
    intro _ _ _ _ agree
    obtain ⟨_, _, left, right, _⟩ := agree
    exact ⟨.neutral left, .neutral right⟩
  reify := by
    intro _ _ _ _ related
    obtain ⟨left, right⟩ := related
    cases left with
    | neutral leftRead =>
      cases right with
      | neutral rightRead => exact ⟨_, _, .absurd leftRead, .absurd rightRead, by trivial⟩
  typesAgree := Conversion.TypesAgree.refl .absurd

theorem RelatedCandidate.pi_reindex {leftType rightType : Value n}
    (domain : RelatedCandidate leftType rightType) {leftClosure rightClosure : Closure n}
    (family : RelatedClosureFamily domain leftClosure rightClosure) (ρ : Renaming n m) :
    (domain.pi family).reindex ρ = (domain.reindex ρ).pi (family.reindex ρ) :=
  ext_holds fun _ _ _ => Iff.rfl

theorem RelatedCandidate.sigma_reindex {leftType rightType : Value n}
    (domain : RelatedCandidate leftType rightType) {leftClosure rightClosure : Closure n}
    (family : RelatedClosureFamily domain leftClosure rightClosure) (ρ : Renaming n m) :
    (domain.sigma family).reindex ρ = (domain.reindex ρ).sigma (family.reindex ρ) :=
  ext_holds fun _ _ _ => Iff.rfl

/-- A value of a blocked type is itself blocked. Its stored annotation
    can be an equivalent blocked type, as happens after conversion. -/
inductive RelatedNeutrals (leftType rightType : Value n) : Value n → Value n → Prop where
  | neutral {leftStored rightStored left right : Neutral n} {i j : Nat}
      (leftAnnotation : Conversion.TypesAgree leftType (.neutral (.universe i) leftStored))
      (rightAnnotation : Conversion.TypesAgree rightType (.neutral (.universe j) rightStored))
      (agree : NeutralsAgree left right) :
    RelatedNeutrals leftType rightType (.neutral (.neutral (.universe i) leftStored) left)
      (.neutral (.neutral (.universe j) rightStored) right)

def RelatedCandidate.unknown {left right : Neutral n} (heads : NeutralsAgree left right)
    (leftLevel rightLevel : Nat) :
    RelatedCandidate (.neutral (.universe leftLevel) left) (.neutral (.universe rightLevel) right) where
  holds := fun ρ =>
    RelatedNeutrals ((.neutral (.universe leftLevel) left : Value n).rename ρ)
      ((.neutral (.universe rightLevel) right : Value n).rename ρ)
  rename := by
    intro _ _ ρ σ _ _ related
    cases related with
    | neutral leftAnnotation rightAnnotation agree =>
      have leftRenamed := leftAnnotation.rename σ
      have rightRenamed := rightAnnotation.rename σ
      simp only [Value.rename_comp] at leftRenamed rightRenamed
      simp only [Value.rename]
      exact .neutral leftRenamed rightRenamed (agree.rename σ)
  reflect := by
    intro _ ρ _ _ agree
    obtain ⟨_, _, leftRead, rightRead, _⟩ := heads.rename ρ
    exact .neutral (.refl (.neutral leftRead)) (.refl (.neutral rightRead)) agree
  reify := by
    intro _ _ _ _ related
    cases related with
    | neutral _ _ agree =>
      obtain ⟨_, _, leftRead, rightRead, equal⟩ := agree
      exact ⟨_, _, .neutral trivial leftRead, .neutral trivial rightRead, equal⟩
  typesAgree := by
    obtain ⟨_, _, leftRead, rightRead, equal⟩ := heads
    exact ⟨_, _, .neutral leftRead, .neutral rightRead, equal⟩

theorem RelatedCandidate.unknown_reindex {left right : Neutral n} (heads : NeutralsAgree left right)
    (leftLevel rightLevel : Nat) (ρ : Renaming n m) :
    (unknown heads leftLevel rightLevel).reindex ρ = unknown (heads.rename ρ) leftLevel rightLevel := by
  apply ext_holds
  intro k σ a b
  simp only [reindex, unknown, Value.rename, Neutral.rename_comp]

theorem RelatedCandidate.pi_apply {A B : Value n} {domain : RelatedCandidate A B}
    {C D : Closure n} {family : RelatedClosureFamily domain C D}
    (functions : (domain.pi family).holds id left right) (arguments : domain.holds id a b) :
    ∃ result otherResult, Applies left a result ∧ Applies right b otherResult ∧
      (family.fiber arguments).relation.holds id result otherResult := by
  obtain ⟨_, _, applied, otherApplied, results⟩ := functions (id : Renaming n n) arguments
  rw [Value.rename_id] at applied otherApplied
  exact ⟨_, _, applied, otherApplied, results⟩

theorem RelatedCandidate.sigma_project {A B : Value n} {domain : RelatedCandidate A B}
    {C D : Closure n} {family : RelatedClosureFamily domain C D}
    (pairs : (domain.sigma family).holds id left right) :
    ∃ first otherFirst, ProjectsFirst left first ∧ ProjectsFirst right otherFirst ∧
    ∃ related : domain.holds id first otherFirst,
      ∃ second otherSecond, ProjectsSecond left second ∧ ProjectsSecond right otherSecond ∧
        (family.fiber related).relation.holds id second otherSecond := by
  obtain ⟨_, _, leftFirst, rightFirst, firsts, _, _, leftSecond, rightSecond, seconds⟩ :=
    pairs (id : Renaming n n)
  rw [Value.rename_id] at leftFirst rightFirst leftSecond rightSecond
  exact ⟨_, _, leftFirst, rightFirst, firsts, _, _, leftSecond, rightSecond, seconds⟩

end Tartlet.Proofs
