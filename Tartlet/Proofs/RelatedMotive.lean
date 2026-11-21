import Tartlet.Proofs.RelatedIntroduction

/-!
# Type-valued families under related substitutions

A motive is related as a function with constant universe codomain.
Applications give interpreted types at that universe level, including
the predecessor and successor fibers of the natural induction step.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

def motiveCodomains (equality : EqualityInterpretation) (level : Nat)
    {A B : Value n} (domain : RelatedCandidate A B) :
    RelatedClosureFamily domain (.constant (.universe level)) (.constant (.universe level)) where
  fiber := fun _ => ⟨.universe level, .universe level, (universeCodeAt equality level).relation⟩
  leftApplies := fun _ => .beta (.var 1)
  rightApplies := fun _ => .beta (.var 1)

abbrev RelatedMotive (equality : EqualityInterpretation) {A B : Value n}
    (domain : RelatedCandidate A B) (level : Nat) (left right : Value n) : Prop :=
  (domain.pi (motiveCodomains equality level domain)).holds id left right

theorem RelatedMotive.raise {A B : Value n} {domain : RelatedCandidate A B}
    (motive : RelatedMotive equality domain level F G) (bound : level ≤ upper) :
    RelatedMotive equality domain upper F G := by
  intro _ ρ _ _ arguments
  obtain ⟨_, _, left, right, results⟩ := motive ρ arguments
  obtain ⟨relation, modeled⟩ := (universeCodeAt_holds equality level id _ _).mp results
  exact ⟨_, _, left, right, (universeCodeAt_holds equality upper id _ _).mpr ⟨relation, InterpretedAt.raise modeled bound⟩⟩

theorem RelatedMotive.applies {A B : Value n} {domain : RelatedCandidate A B}
    (motive : RelatedMotive equality domain level F G) (ρ : Renaming n k)
    (arguments : domain.holds ρ a b) :
    ∃ fiber : RelatedFiber k, Applies (F.rename ρ) a fiber.left ∧ Applies (G.rename ρ) b fiber.right ∧
      InterpretedAt equality level fiber.relation := by
  obtain ⟨_, _, left, right, results⟩ := motive ρ arguments
  obtain ⟨relation, interpreted⟩ := (universeCodeAt_holds equality level id _ _).mp results
  exact ⟨⟨_, _, relation⟩, left, right, interpreted⟩

noncomputable def RelatedMotive.fiber {A B : Value n} {domain : RelatedCandidate A B}
    (motive : RelatedMotive equality domain level F G) (ρ : Renaming n k) (arguments : domain.holds ρ a b) :
    RelatedFiber k :=
  Classical.choose (motive.applies ρ arguments)

theorem RelatedMotive.leftApplies {A B : Value n} {domain : RelatedCandidate A B}
    (motive : RelatedMotive equality domain level F G) (ρ : Renaming n k) (arguments : domain.holds ρ a b) :
    Applies (F.rename ρ) a (motive.fiber ρ arguments).left :=
  (Classical.choose_spec (motive.applies ρ arguments)).1

theorem RelatedMotive.rightApplies {A B : Value n} {domain : RelatedCandidate A B}
    (motive : RelatedMotive equality domain level F G) (ρ : Renaming n k) (arguments : domain.holds ρ a b) :
    Applies (G.rename ρ) b (motive.fiber ρ arguments).right :=
  (Classical.choose_spec (motive.applies ρ arguments)).2.1

theorem RelatedMotive.fiberInterpreted {A B : Value n} {domain : RelatedCandidate A B}
    (motive : RelatedMotive equality domain level F G) (ρ : Renaming n k) (arguments : domain.holds ρ a b) :
    InterpretedAt equality level (motive.fiber ρ arguments).relation :=
  (Classical.choose_spec (motive.applies ρ arguments)).2.2

/-- A lambda motive is related by interpreting its formed body in the
    substitutions extended with related arguments. -/
theorem RelatedEvaluation.lambdaMotive {context : SemanticContext n}
    {leftAssignment rightAssignment leftEnv rightEnv : Environment m n}
    (substitution : RelatedSubstitution equality context leftAssignment rightAssignment leftEnv rightEnv)
    (domain : RelatedTypeAt equality leftAssignment rightAssignment A)
    (body : ∀ {k} {s t env env' : Environment k (n + 1)},
      RelatedSubstitution equality (context.bind A) s t env env' →
      RelatedFormation equality env env' bodyTerm level) :
    RelatedEvaluation equality leftAssignment rightAssignment leftEnv rightEnv (.lam bodyTerm)
      (.pi A (.constant (.universe level))) := by
  obtain ⟨_, _, relation, domainLevel, left, right, interpreted⟩ := domain
  have codomainModel {k} : InterpretedAt equality (max domainLevel (level + 1))
      ((universeCodeAt equality level).relation (n := k)) :=
    .sort (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))
  have expected : RelatedTypeAt equality leftAssignment rightAssignment (.pi A (.constant (.universe level))) :=
    ⟨_, _, relation.pi (motiveCodomains equality level relation), max domainLevel (level + 1),
      .pi left (.syntax (.extend .empty .universe)), .pi right (.syntax (.extend .empty .universe)),
      .pi (interpreted.raise (Nat.le_max_left _ _)) (fun _ => codomainModel)⟩
  exact RelatedEvaluation.lambda substitution expected (.beta (.var 1))
    (fun bound _ => (body bound).evaluation)

/-- The inner codomain of the step computes the successor fiber. The
    argument at the induction hypothesis does not occur in that code. -/
private def stepSuccessorBody : Term 3 :=
  .app (.var 2) (.add1 (.var 1))

private noncomputable def RelatedMotive.successorFamily {F G : Value n}
    (motive : RelatedMotive equality RelatedCandidate.nat level F G)
    (ρ : Renaming n k) {a b : Value k} (predecessors : RelatedNaturals a b) :
    RelatedClosureFamily (motive.fiber ρ predecessors).relation
      (.syntax (.extend (.extend .empty (F.rename ρ)) a) stepSuccessorBody)
      (.syntax (.extend (.extend .empty (G.rename ρ)) b) stepSuccessorBody) where
  fiber := fun {_} {σ} {_ _} _ => motive.fiber (σ ∘ ρ) (.add1 (predecessors.rename σ))
  leftApplies := by
    intro _ σ _ _ _
    exact .beta (.app (.var 2) (.add1 (.var 1)) (by
      change Applies ((F.rename ρ).rename σ) (.add1 (a.rename σ)) _
      rw [Value.rename_comp]
      exact motive.leftApplies (σ ∘ ρ) (.add1 (predecessors.rename σ))))
  rightApplies := by
    intro _ σ _ _ _
    exact .beta (.app (.var 2) (.add1 (.var 1)) (by
      change Applies ((G.rename ρ).rename σ) (.add1 (b.rename σ)) _
      rw [Value.rename_comp]
      exact motive.rightApplies (σ ∘ ρ) (.add1 (predecessors.rename σ))))

noncomputable def RelatedMotive.stepCodomains {F G : Value n}
    (motive : RelatedMotive equality RelatedCandidate.nat level F G) :
    RelatedClosureFamily (RelatedCandidate.nat (n := n))
      (.syntax (.extend .empty F) (.pi (.app (.var 1) (.var 0)) stepSuccessorBody))
      (.syntax (.extend .empty G) (.pi (.app (.var 1) (.var 0)) stepSuccessorBody)) where
  fiber := fun {_} {ρ} {_ _} predecessors =>
    ⟨_, _, (motive.fiber ρ predecessors).relation.pi (motive.successorFamily ρ predecessors)⟩
  leftApplies := by
    intro _ ρ _ _ predecessors
    exact .beta (.pi _ (.app (.var 1) (.var 0) (motive.leftApplies ρ predecessors)))
  rightApplies := by
    intro _ ρ _ _ predecessors
    exact .beta (.pi _ (.app (.var 1) (.var 0) (motive.rightApplies ρ predecessors)))

/-- A related motive gives related step types by interpreting both
    dependent codomains of `Step(M)`. -/
theorem RelatedMotive.inductionStep {F G : Value n}
    (motive : RelatedMotive equality RelatedCandidate.nat level F G) :
    InterpretedAt equality level (RelatedCandidate.nat.pi motive.stepCodomains) := by
  apply InterpretsRelated.pi .nat
  intro _ ρ _ _ predecessors
  apply InterpretsRelated.pi (motive.fiberInterpreted ρ predecessors)
  intro _ σ _ _ _
  exact motive.fiberInterpreted (σ ∘ ρ) (.add1 (predecessors.rename σ))

theorem RelatedMotive.stepTypeReplay {motive : Value n} {value : Value k} {σ : Environment k n}
    (replayed : Value.Reevaluates σ motive value) :
    Value.Reevaluates σ (indNatStepType motive) (indNatStepType value) :=
  .pi .nat (.syntax (.extend .empty replayed))

private theorem RelatedMotive.fiber_congr {A B : Value n} {domain : RelatedCandidate A B}
    (motive : RelatedMotive equality domain level F G)
    {ρ σ : Renaming n k} {a b a' b' : Value k}
    (arguments : domain.holds ρ a b) (otherArguments : domain.holds σ a' b')
    (sameRenaming : ρ = σ) (sameLeft : a = a') (sameRight : b = b') :
    motive.fiber ρ arguments = motive.fiber σ otherArguments := by
  cases sameRenaming
  cases sameLeft
  cases sameRight
  rfl

private theorem NeutralsAgree.indNat {left right : Neutral n} {M N a b s t : TypedValue n} {i j : Nat}
    (targets : NeutralsAgree left right) (motives : RelatedReadBack M.type N.type M.value N.value)
    (bases : RelatedReadBack a.type b.type a.value b.value)
    (steps : RelatedReadBack s.type t.type s.value t.value) :
    NeutralsAgree (.indNat left M a s i) (.indNat right N b t j) := by
  obtain ⟨_, _, leftTarget, rightTarget, targetsEqual⟩ := targets
  obtain ⟨_, _, leftMotive, rightMotive, motivesEqual⟩ := motives
  obtain ⟨_, _, leftBase, rightBase, basesEqual⟩ := bases
  obtain ⟨_, _, leftStep, rightStep, stepsEqual⟩ := steps
  exact ⟨_, _, .indNat i leftTarget leftMotive leftBase leftStep, .indNat j rightTarget rightMotive rightBase rightStep,
    ⟨targetsEqual, motivesEqual, basesEqual, stepsEqual⟩⟩

/-- Reading a type-valued function is independent of the universe
    annotation on its constant codomain. -/
theorem _root_.Tartlet.Semantics.ReadsTerm.motiveLevel {A F : Value n}
    (read : ReadsTerm (.pi A (.constant (.universe i))) F term) (j : Nat) :
    ReadsTerm (.pi A (.constant (.universe j))) F term := by
  cases read with
  | lam applied atFresh body =>
    have atUniverse : AppliesClosure (Closure.constant (.universe i : Value n)).weaken A.freshNeutral
        (.universe i) := .beta (.var 1)
    cases applied.deterministic atUniverse
    cases body with
    | «universe» _ readType => exact .lam (.beta (.var 1)) atFresh (.universe j readType)
    | neutral impossible _ => exact impossible.elim
  | neutral impossible _ => exact impossible.elim

theorem RelatedReadBack.motiveLevels {A B F G : Value n}
    (read : RelatedReadBack (.pi A (.constant (.universe level))) (.pi B (.constant (.universe level))) F G)
    (i j : Nat) :
    RelatedReadBack (.pi A (.constant (.universe i))) (.pi B (.constant (.universe j))) F G := by
  obtain ⟨_, _, left, right, same⟩ := read
  exact ⟨_, _, left.motiveLevel i, right.motiveLevel j, same⟩

/-- Related targets give related induction results. Each evaluation
    keeps its own universe annotation on the saved motive. -/
theorem RelatedMotive.inductsAtLevels {F G : Value n}
    (motive : RelatedMotive equality RelatedCandidate.nat level F G)
    (bases : (motive.fiber id (RelatedNaturals.zero (n := n))).relation.holds id base otherBase)
    (steps : (RelatedCandidate.nat.pi motive.stepCodomains).holds id step otherStep)
    (targets : RelatedNaturals target otherTarget) :
    ∃ result otherResult, Inducts target F base step leftLevel result ∧
      Inducts otherTarget G otherBase otherStep rightLevel otherResult ∧
      (motive.fiber id targets).relation.holds id result otherResult := by
  induction targets with
  | zero => exact ⟨_, _, .zero, .zero, bases⟩
  | @add1 a b predecessors ih =>
    obtain ⟨_, _, leftHypothesis, rightHypothesis, hypotheses⟩ :=
      RelatedCandidate.pi_apply steps predecessors
    obtain ⟨_, _, leftInduction, rightInduction, inductions⟩ := ih
    have functions : ((motive.fiber id predecessors).relation.pi
        (motive.successorFamily id predecessors)).holds id _ _ := hypotheses
    obtain ⟨_, _, leftResult, rightResult, results⟩ := RelatedCandidate.pi_apply functions inductions
    refine ⟨_, _, .add1 leftHypothesis leftInduction leftResult,
      .add1 rightHypothesis rightInduction rightResult, ?_⟩
    have same := motive.fiber_congr (ρ := id ∘ id) (σ := id) (.add1 (predecessors.rename id)) (.add1 predecessors)
      rfl (congrArg Value.add1 a.rename_id) (congrArg Value.add1 b.rename_id)
    rw [← same]
    exact results
  | @neutral p q agree =>
    let zeroType := motive.fiber id (RelatedNaturals.zero (n := n))
    let resultType := motive.fiber id (.neutral agree)
    have atZero := motive.leftApplies id (RelatedNaturals.zero (n := n))
    have atOtherZero := motive.rightApplies id (RelatedNaturals.zero (n := n))
    have atTarget := motive.leftApplies id (.neutral agree)
    have atOtherTarget := motive.rightApplies id (.neutral agree)
    rw [Value.rename_id] at atZero atOtherZero atTarget atOtherTarget
    have motiveRead := RelatedCandidate.reifyAtIdentity
      (RelatedCandidate.nat.pi (motiveCodomains equality level RelatedCandidate.nat)) motive
    have stepRead := (RelatedCandidate.nat.pi motive.stepCodomains).reifyAtIdentity steps
    have heads := agree.indNat
      (M := ⟨.pi .nat (.constant (.universe leftLevel)), F⟩)
      (N := ⟨.pi .nat (.constant (.universe rightLevel)), G⟩)
      (a := ⟨zeroType.left, base⟩) (b := ⟨zeroType.right, otherBase⟩)
      (s := ⟨indNatStepType F, step⟩) (t := ⟨indNatStepType G, otherStep⟩)
      (i := leftLevel) (j := rightLevel) (motiveRead.motiveLevels leftLevel rightLevel)
      (zeroType.relation.reifyAtIdentity bases) stepRead
    exact ⟨_, _, .neutral atZero atTarget, .neutral atOtherZero atOtherTarget,
      resultType.relation.reflectAtIdentity heads⟩

theorem RelatedMotive.inducts {F G : Value n}
    (motive : RelatedMotive equality RelatedCandidate.nat level F G)
    (bases : (motive.fiber id (RelatedNaturals.zero (n := n))).relation.holds id base otherBase)
    (steps : (RelatedCandidate.nat.pi motive.stepCodomains).holds id step otherStep)
    (targets : RelatedNaturals target otherTarget) :
    ∃ result otherResult, Inducts target F base step level result ∧
      Inducts otherTarget G otherBase otherStep level otherResult ∧
      (motive.fiber id targets).relation.holds id result otherResult :=
  motive.inductsAtLevels bases steps targets

theorem RelatedEvaluation.induction {context : SemanticContext n}
    {leftAssignment rightAssignment leftEnv rightEnv : Environment m n}
    (substitution : RelatedSubstitution equality context leftAssignment rightAssignment leftEnv rightEnv)
    (target : RelatedEvaluation equality leftAssignment rightAssignment leftEnv rightEnv targetTerm .nat)
    (motive : RelatedEvaluation equality leftAssignment rightAssignment leftEnv rightEnv motiveTerm
      (.pi .nat (.constant (.universe level))))
    (base : RelatedTypeAt equality leftAssignment rightAssignment baseType →
      RelatedEvaluation equality leftAssignment rightAssignment leftEnv rightEnv baseTerm baseType)
    (step : RelatedTypeAt equality leftAssignment rightAssignment (indNatStepType motiveValue) →
      RelatedEvaluation equality leftAssignment rightAssignment leftEnv rightEnv stepTerm
        (indNatStepType motiveValue))
    (originalTarget : Evaluates context.values targetTerm targetValue)
    (originalMotive : Evaluates context.values motiveTerm motiveValue)
    (originalBase : Applies motiveValue .zero baseType)
    (originalResult : Applies motiveValue targetValue resultType) :
    RelatedEvaluation equality leftAssignment rightAssignment leftEnv rightEnv
      (.indNat targetTerm motiveTerm baseTerm stepTerm level) resultType := by
  obtain ⟨_, _, leftTarget, rightTarget, targetValues⟩ := target
  obtain ⟨F, G, leftEval, rightEval, motiveValues⟩ := motive
  have targets : RelatedNaturals _ _ :=
    targetValues.member .nat .nat (.nat (level := 0))
  let motiveRelation := (RelatedCandidate.nat (n := m)).pi (motiveCodomains equality level RelatedCandidate.nat)
  have motiveModel : InterpretedAt equality (level + 1) motiveRelation :=
    .pi .nat (fun _ => .sort (Nat.lt_succ_self level))
  have motives : RelatedMotive equality RelatedCandidate.nat level F G :=
    motiveValues.member (.pi .nat (.syntax (.extend .empty .universe)))
      (.pi .nat (.syntax (.extend .empty .universe))) motiveModel
  have leftMotive := originalMotive.reevaluates leftEval substitution.leftReevaluation
  have rightMotive := originalMotive.reevaluates rightEval substitution.rightReevaluation
  have leftAtZero := motives.leftApplies id (RelatedNaturals.zero (n := m))
  have rightAtZero := motives.rightApplies id (RelatedNaturals.zero (n := m))
  have leftAtTarget := motives.leftApplies id targets
  have rightAtTarget := motives.rightApplies id targets
  rw [Value.rename_id] at leftAtZero rightAtZero leftAtTarget rightAtTarget
  have leftBaseType := originalBase.reevaluates leftAtZero leftMotive .zero
  have rightBaseType := originalBase.reevaluates rightAtZero rightMotive .zero
  have baseModel := motives.fiberInterpreted id .zero
  obtain ⟨_, _, leftBase, rightBase, baseValues⟩ :=
    base ⟨_, _, _, _, leftBaseType, rightBaseType, baseModel⟩
  have bases := baseValues.member leftBaseType rightBaseType baseModel
  have leftStepType := RelatedMotive.stepTypeReplay leftMotive
  have rightStepType := RelatedMotive.stepTypeReplay rightMotive
  obtain ⟨_, _, leftStep, rightStep, stepValues⟩ :=
    step ⟨_, _, _, _, leftStepType, rightStepType, motives.inductionStep⟩
  have steps : (RelatedCandidate.nat.pi motives.stepCodomains).holds id _ _ :=
    stepValues.member leftStepType rightStepType motives.inductionStep
  obtain ⟨_, _, leftInducted, rightInducted, results⟩ := motives.inducts bases steps targets
  exact ⟨_, _, .indNat level leftTarget leftEval leftBase leftStep leftInducted,
    .indNat level rightTarget rightEval rightBase rightStep rightInducted,
    _, _, (motives.fiber id targets).relation, level,
    originalResult.reevaluates leftAtTarget leftMotive
      (originalTarget.reevaluates leftTarget substitution.leftReevaluation),
    originalResult.reevaluates rightAtTarget rightMotive
      (originalTarget.reevaluates rightTarget substitution.rightReevaluation),
    motives.fiberInterpreted id targets, results⟩

end Tartlet.Proofs
