import Tartlet.Proofs.OriginInterpretation

/-!
# Comparing replays with a common assignment

Comparing type read-backs across a binder requires two source contexts.
The comparison uses the same assignment in both contexts. In a dependent
fiber, compare at the left argument and then use the right family's
interpretation to pass from the left argument to the right one.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

/-- An origin that can be interpreted in every related substitution. -/
def StableType (context : SemanticContext n) (type : Value n) : Prop :=
  ∀ {m} {s t env env' : Environment m n},
    RelatedSubstitution .standard context s t env env' → RelatedTypeAt .standard s t type

def StableOperand (context : SemanticContext n) (type value : Value n) : Prop :=
  ∀ {m} {s t env env' : Environment m n},
    RelatedSubstitution .standard context s t env env' → RelatedOperandAt s t type value

theorem StableType.weakenAcross {source : SemanticContext n} {extended : SemanticContext (n + 1)}
    {A extraType : Value n} {extraValue : Value (n + 1)}
    (stable : StableType source A)
    (types : extended.types = source.types.weaken.extend extraType.weaken)
    (values : extended.values = source.values.weaken.extend extraValue) :
    StableType extended A.weaken := by
  intro _ s t env env' sub
  cases s <;> cases t <;> cases env <;> cases env'
  obtain ⟨_, _, candidate, level, left, right, model⟩ := stable (sub.beforeExtension types values)
  exact ⟨_, _, candidate, level, left.underExtension _, right.underExtension _, model⟩

theorem StableOperand.weakenAcross {source : SemanticContext n} {extended : SemanticContext (n + 1)}
    {A a extraType : Value n} {extraValue : Value (n + 1)}
    (stable : StableOperand source A a)
    (types : extended.types = source.types.weaken.extend extraType.weaken)
    (values : extended.values = source.values.weaken.extend extraValue) :
    StableOperand extended A.weaken a.weaken := by
  intro _ s t env env' sub
  cases s <;> cases t <;> cases env <;> cases env'
  exact (stable (sub.beforeExtension types values)).underExtension _ _

theorem TypeOrigin.stable {context : SemanticContext n} (origin : TypeOrigin available context type)
    (comparisons : ∀ {node}, available node → LocalComparisons node) : StableType context type :=
  fun substitution => origin.related comparisons substitution

theorem OperandOrigin.stable {context : SemanticContext n} (origin : OperandOrigin available context type value)
    (comparisons : ∀ {node}, available node → LocalComparisons node) : StableOperand context type value :=
  fun substitution => origin.related comparisons substitution

/-- The replays of two types have a joint interpretation when both source
    contexts are interpreted at the same assignment. The lexical slots
    of each source context can evaluate to different environments. -/
def DiagonalTypeComparison (source target : SemanticContext n) (A B : Value n) : Prop :=
  ∀ {m} {s leftEnv rightEnv : Environment m n} {X Y},
    RelatedSubstitution .standard source s s leftEnv leftEnv →
    RelatedSubstitution .standard target s s rightEnv rightEnv →
    Value.Reevaluates s A X → Value.Reevaluates s B Y →
    ∃ (candidate : RelatedCandidate X Y) (level : Nat), InterpretedAt .standard level candidate

/-- An operand keeps its evaluations when conversion moves it to the
    expected type. Use the left diagonal substitution for the comparison,
    and retain the two-sided substitution for membership. -/
theorem StableOperand.convert {context : SemanticContext n} {A B a : Value n}
    (stable : StableOperand context A a) (expected : StableType context B)
    (agrees : DiagonalTypeComparison context context A B) : StableOperand context B a := by
  intro _ _ _ _ _ sub
  obtain ⟨_, _, leftValue, rightValue, member⟩ := stable sub
  refine ⟨_, _, leftValue, rightValue, member.convert (expected sub) ?_⟩
  intro source target
  obtain ⟨_, _, _, _, leftType, _, _⟩ := source
  obtain ⟨_, _, _, _, rightType, _, _⟩ := target
  obtain ⟨joint, level, model⟩ := agrees sub.leftDiagonal sub.leftDiagonal leftType rightType
  exact ⟨_, _, joint, level, leftType, rightType, model⟩

theorem LocalComparisons.conversion {context : SemanticContext n}
    {typed : Synthesizes context expression term actual}
    {agrees : Conversion.TypesAgree actual expected}
    (comparisons : LocalComparisons (.check (.conv typed agrees)))
    (source : StableType context actual) (target : StableType context expected) :
    DiagonalTypeComparison context context actual expected := by
  intro _ _ _ _ _ _ sub _ left right
  obtain ⟨_, _, joint, level, leftType, rightType, model⟩ :=
    comparisons.check (typed := typed) (agrees := agrees) .root sub (source sub) (target sub)
  cases left.deterministic leftType
  cases right.deterministic rightType
  exact ⟨joint, level, model⟩

def DiagonalValueComparison (source target : SemanticContext n) (A B a b : Value n) : Prop :=
  ∀ {m} {s leftEnv rightEnv : Environment m n} {X Y x y},
    RelatedSubstitution .standard source s s leftEnv leftEnv →
    RelatedSubstitution .standard target s s rightEnv rightEnv →
    Value.Reevaluates s A X → Value.Reevaluates s B Y →
    Value.Reevaluates s a x → Value.Reevaluates s b y →
    ∃ (candidate : RelatedCandidate X Y) (level : Nat),
      InterpretedAt .standard level candidate ∧ candidate.holds id x y

theorem StableType.at_replay {context : SemanticContext n} {type : Value n}
    (stable : StableType context type) (substitution : RelatedSubstitution .standard context s s env env)
    (replay : Value.Reevaluates s type value) :
    ∃ (candidate : RelatedCandidate value value) (level : Nat), InterpretedAt .standard level candidate := by
  obtain ⟨_, _, candidate, level, left, right, model⟩ := stable substitution
  cases replay.deterministic left
  cases replay.deterministic right
  exact ⟨candidate, level, model⟩

theorem StableOperand.at_replay {context : SemanticContext n} {type value : Value n}
    (stable : StableOperand context type value) (substitution : RelatedSubstitution .standard context s s env env)
    (typeReplay : Value.Reevaluates s type A) (valueReplay : Value.Reevaluates s value a) :
    ∃ (candidate : RelatedCandidate A A) (level : Nat),
      InterpretedAt .standard level candidate ∧ candidate.holds id a a := by
  obtain ⟨_, _, valueLeft, valueRight, _, _, candidate, level, typeLeft, typeRight, model, member⟩ :=
    stable substitution
  cases typeReplay.deterministic typeLeft
  cases typeReplay.deterministic typeRight
  cases valueReplay.deterministic valueLeft
  cases valueReplay.deterministic valueRight
  exact ⟨candidate, level, model, member⟩

theorem DiagonalTypeComparison.identical {source target : SemanticContext n} {type : Value n}
    (stable : StableType source type) : DiagonalTypeComparison source target type type := by
  intro _ _ _ _ _ _ sub _ left right
  cases left.deterministic right
  exact stable.at_replay sub left

theorem DiagonalTypeComparison.of_rigid {source target : SemanticContext n} {A B : Value n}
    (stable : StableType source A) (agrees : Conversion.TypesAgree A B)
    (rigid : RigidType A ∨ RigidType B) : DiagonalTypeComparison source target A B := by
  have same := rigid.elim (fun type => type.eq_of_agrees agrees)
    (fun type => (type.eq_of_agrees agrees.symm).symm)
  cases same
  intro _ _ _ _ _ _ sub revised left right
  exact DiagonalTypeComparison.identical stable sub revised left right

/-- Interpreting both endpoints of an equality at the common assignment
    gives an interpretation of the equality type. -/
theorem DiagonalTypeComparison.equality {source target : SemanticContext n} {A B a b c d : Value n}
    (initial : DiagonalValueComparison source target A B a c)
    (final : DiagonalValueComparison source target A B b d) :
    DiagonalTypeComparison source target (.eq A a b) (.eq B c d) := by
  intro _ _ _ _ _ _ sub revised left right
  cases left with
  | eq leftType leftStart leftEnd =>
    cases right with
    | eq rightType rightStart rightEnd =>
      obtain ⟨carrier, _, model, starts⟩ := initial sub revised leftType rightType leftStart rightStart
      obtain ⟨other, _, otherModel, ends⟩ := final sub revised leftType rightType leftEnd rightEnd
      cases InterpretedAt.unique model otherModel
      exact ⟨_, _, .eq model starts ends⟩

theorem Value.Reevaluates.renameTarget {s : Environment m n} {source : Value n}
    (replay : Value.Reevaluates s source value) (ρ : Renaming m k) :
    Value.Reevaluates (s.rename ρ) source (value.rename ρ) := by
  simpa only [Value.rename_id] using replay.reindex id ρ (Environment.lookup_rename s ρ)

theorem Closure.Reevaluates.renameTarget {s : Environment m n} {source : Closure n}
    (replay : Closure.Reevaluates s source value) (ρ : Renaming m k) :
    Closure.Reevaluates (s.rename ρ) source (value.rename ρ) := by
  simpa only [Closure.rename_id] using replay.reindex id ρ (Environment.lookup_rename s ρ)

private theorem compareCodomains {source target : SemanticContext n} {A B : Value n} {C D : Closure n}
    {s leftEnv rightEnv : Environment m n} {X Y : Value m} {L M : Closure m}
    {leftDomain : RelatedCandidate X X} {rightDomain : RelatedCandidate Y Y} {joint : RelatedCandidate X Y}
    {leftFamily : RelatedClosureFamily leftDomain L L} {rightFamily : RelatedClosureFamily rightDomain M M}
    (sub : RelatedSubstitution .standard source s s leftEnv leftEnv)
    (revised : RelatedSubstitution .standard target s s rightEnv rightEnv)
    (leftType : Value.Reevaluates s A X) (rightType : Value.Reevaluates s B Y)
    (leftClosure : Closure.Reevaluates s C L) (rightClosure : Closure.Reevaluates s D M)
    (leftProbe : AppliesClosure C.weaken A.freshNeutral first)
    (rightProbe : AppliesClosure D.weaken B.freshNeutral second)
    (leftModel : InterpretedAt .standard i leftDomain) (rightModel : InterpretedAt .standard j rightDomain)
    (jointModel : InterpretedAt .standard i joint)
    (leftFibers : ∀ {k} {ρ : Renaming m k} {a b} (args : leftDomain.holds ρ a b),
      InterpretedAt .standard i (leftFamily.fiber args).relation)
    (rightFibers : ∀ {k} {ρ : Renaming m k} {a b} (args : rightDomain.holds ρ a b),
      InterpretedAt .standard j (rightFamily.fiber args).relation)
    (body : DiagonalTypeComparison (source.bind A) (target.bind B) first second) :
    ∃ family : RelatedClosureFamily joint L M, ∀ {k} {ρ : Renaming m k} {a b} (args : joint.holds ρ a b),
      InterpretedAt .standard i (family.fiber args).relation := by
  apply RelatedClosureFamily.of_outputs
  intro k ρ a b args
  have left := (InterpretedAt.holds_iff_shared jointModel leftModel (.inl rfl) ρ).mp args
  have right := (InterpretedAt.holds_iff_shared jointModel rightModel (.inr rfl) ρ).mp args
  have leftSelf := InterpretedAt.transitive leftModel left (InterpretedAt.symmetric leftModel left)
  have rightSelf := InterpretedAt.transitive rightModel right (InterpretedAt.symmetric rightModel right)
  have leftReplay := Value.Reevaluates.renameTarget leftType ρ
  have rightReplay := Value.Reevaluates.renameTarget rightType ρ
  have lhs := (sub.rename ρ).bind
    ⟨_, _, leftDomain.reindex ρ, _, leftReplay, leftReplay, leftModel.reindex ρ, leftSelf⟩
  have rhs := (revised.rename ρ).bind
    ⟨_, _, rightDomain.reindex ρ, _, rightReplay, rightReplay, rightModel.reindex ρ, rightSelf⟩
  have leftAtA := leftFamily.leftApplies leftSelf
  have rightAtA := rightFamily.leftApplies right
  have rightAtB := rightFamily.rightApplies right
  have openedLeft := leftProbe.reevaluates leftAtA
    (.lam ((Closure.Reevaluates.renameTarget leftClosure ρ).underExtension a)) (.neutral (.var 0))
  have openedRight := rightProbe.reevaluates rightAtA
    (.lam ((Closure.Reevaluates.renameTarget rightClosure ρ).underExtension a)) (.neutral (.var 0))
  obtain ⟨crossed, _, crossedModel⟩ := body lhs rhs openedLeft openedRight
  have lowered := InterpretedAt.at_level_of_shared_type crossedModel (leftFibers leftSelf) (.inl rfl)
  obtain ⟨joined, model⟩ := InterpretedAt.compose_at_left_level lowered (rightFibers right)
  exact ⟨⟨_, _, joined⟩, leftAtA, rightAtB, model⟩

theorem DiagonalTypeComparison.pi {source target : SemanticContext n} {A B : Value n} {C D : Closure n}
    (leftStable : StableType source (.pi A C)) (rightStable : StableType target (.pi B D))
    (domains : DiagonalTypeComparison source target A B)
    (leftProbe : AppliesClosure C.weaken A.freshNeutral first)
    (rightProbe : AppliesClosure D.weaken B.freshNeutral second)
    (bodies : DiagonalTypeComparison (source.bind A) (target.bind B) first second) :
    DiagonalTypeComparison source target (.pi A C) (.pi B D) := by
  intro _ _ _ _ _ _ sub revised left right
  cases left with
  | pi leftDomain leftClosure =>
    cases right with
    | pi rightDomain rightClosure =>
      obtain ⟨_, _, leftModel⟩ := leftStable.at_replay sub (.pi leftDomain leftClosure)
      obtain ⟨_, _, rightModel⟩ := rightStable.at_replay revised (.pi rightDomain rightClosure)
      obtain ⟨_, _, domain⟩ := domains sub revised leftDomain rightDomain
      cases leftModel with
      | pi leftDomainModel leftFibers =>
        cases rightModel with
        | pi rightDomainModel rightFibers =>
          have atLevel := InterpretedAt.at_level_of_shared_type domain leftDomainModel (.inl rfl)
          obtain ⟨_, fibers⟩ := compareCodomains sub revised leftDomain rightDomain leftClosure rightClosure
            leftProbe rightProbe leftDomainModel rightDomainModel atLevel leftFibers rightFibers bodies
          exact ⟨_, _, .pi atLevel fibers⟩

theorem DiagonalTypeComparison.sigma {source target : SemanticContext n} {A B : Value n} {C D : Closure n}
    (leftStable : StableType source (.sigma A C)) (rightStable : StableType target (.sigma B D))
    (domains : DiagonalTypeComparison source target A B)
    (leftProbe : AppliesClosure C.weaken A.freshNeutral first)
    (rightProbe : AppliesClosure D.weaken B.freshNeutral second)
    (bodies : DiagonalTypeComparison (source.bind A) (target.bind B) first second) :
    DiagonalTypeComparison source target (.sigma A C) (.sigma B D) := by
  intro _ _ _ _ _ _ sub revised left right
  cases left with
  | sigma leftDomain leftClosure =>
    cases right with
    | sigma rightDomain rightClosure =>
      obtain ⟨_, _, leftModel⟩ := leftStable.at_replay sub (.sigma leftDomain leftClosure)
      obtain ⟨_, _, rightModel⟩ := rightStable.at_replay revised (.sigma rightDomain rightClosure)
      obtain ⟨_, _, domain⟩ := domains sub revised leftDomain rightDomain
      cases leftModel with
      | sigma leftDomainModel leftFibers =>
        cases rightModel with
        | sigma rightDomainModel rightFibers =>
          have atLevel := InterpretedAt.at_level_of_shared_type domain leftDomainModel (.inl rfl)
          obtain ⟨_, fibers⟩ := compareCodomains sub revised leftDomain rightDomain leftClosure rightClosure
            leftProbe rightProbe leftDomainModel rightDomainModel atLevel leftFibers rightFibers bodies
          exact ⟨_, _, .sigma atLevel fibers⟩

/-- The domain and instantiated body of a stable function type are
    stable independently. -/
theorem StableType.piDomain {context : SemanticContext n} {A : Value n}
    (stable : StableType context (.pi A C)) : StableType context A :=
  fun substitution => (stable substitution).piDomain

theorem StableType.piFiber {context : SemanticContext n} {A a B : Value n}
    (stable : StableType context (.pi A C)) (argument : StableOperand context A a)
    (applied : AppliesClosure C a B) : StableType context B :=
  fun sub => (stable sub).piFiber (argument sub) applied

theorem StableType.sigmaFiber {context : SemanticContext n} {A a B : Value n}
    (stable : StableType context (.sigma A C)) (argument : StableOperand context A a)
    (applied : AppliesClosure C a B) : StableType context B :=
  fun sub => (stable sub).sigmaFiber (argument sub) applied

theorem StableType.sigmaDomain {context : SemanticContext n} {A : Value n}
    (stable : StableType context (.sigma A C)) : StableType context A :=
  fun substitution => (stable substitution).sigmaDomain

theorem StableType.equalityLeft {context : SemanticContext n} {A a b : Value n}
    (stable : StableType context (.eq A a b)) : StableOperand context A a :=
  fun substitution => (stable substitution).equalityOperands.1

theorem StableType.equalityRight {context : SemanticContext n} {A a b : Value n}
    (stable : StableType context (.eq A a b)) : StableOperand context A b :=
  fun substitution => (stable substitution).equalityOperands.2

theorem StableType.equalityCarrier {context : SemanticContext n} {A a b : Value n}
    (stable : StableType context (.eq A a b)) : StableType context A := by
  intro _ _ _ _ _ sub
  obtain ⟨_, _, _, _, member⟩ := (stable sub).equalityOperands.1
  exact member.type

theorem StableType.openPi {context : SemanticContext n} {A : Value n}
    (stable : StableType context (.pi A C))
    (opened : AppliesClosure C.weaken A.freshNeutral B) :
    StableType (context.bind A) B := by
  intro _ s t env env' sub
  cases s with
  | extend =>
    cases t with
    | extend =>
      cases env with
      | extend =>
        cases env' with
        | extend => exact (stable sub.beforeBind).openedPiFiber sub.bindArgument opened

theorem StableType.openSigma {context : SemanticContext n} {A : Value n}
    (stable : StableType context (.sigma A C))
    (opened : AppliesClosure C.weaken A.freshNeutral B) :
    StableType (context.bind A) B :=
  StableType.openPi (fun substitution => by
    obtain ⟨_, _, _, _, left, right, interpreted⟩ := stable substitution
    cases left with
    | sigma leftDomain leftClosure =>
      cases right with
      | sigma rightDomain rightClosure =>
        cases interpreted with
        | sigma domains fibers => exact ⟨_, _, _, _, .pi leftDomain leftClosure,
            .pi rightDomain rightClosure, .pi domains fibers⟩) opened

/-- When the replays produce the same value, its existing self-membership
    suffices at the joint interpretation of the types. -/
theorem DiagonalValueComparison.same_replay {source target : SemanticContext n}
    {A B a b : Value n} (stable : StableOperand source A a) (types : DiagonalTypeComparison source target A B)
    (same : ∀ {m} {s : Environment m n} {x y}, Value.Reevaluates s a x → Value.Reevaluates s b y → x = y) :
    DiagonalValueComparison source target A B a b := by
  intro _ _ _ _ _ _ _ _ sub revised left right atA atB
  cases same atA atB
  obtain ⟨old, _, oldModel, member⟩ := stable.at_replay sub left atA
  obtain ⟨joint, level, compared⟩ := types sub revised left right
  exact ⟨joint, level, compared, (InterpretedAt.holds_iff_shared oldModel compared (.inl rfl) id).mp member⟩

theorem DiagonalValueComparison.trivial {source target : SemanticContext n} {a b : Value n}
    (left : StableOperand source .trivial a) (right : StableOperand target .trivial b) :
    DiagonalValueComparison source target .trivial .trivial a b := by
  intro _ _ _ _ _ _ _ _ sub revised A B x y
  cases A
  cases B
  obtain ⟨_, _, firstModel, first⟩ := left.at_replay sub .trivial x
  obtain ⟨_, _, secondModel, second⟩ := right.at_replay revised .trivial y
  cases firstModel
  cases secondModel
  exact ⟨_, 0, .trivial, first.1, second.2⟩

theorem DiagonalValueComparison.absurd {source target : SemanticContext n} {a b : Value n}
    (left : StableOperand source .absurd a) (right : StableOperand target .absurd b) :
    DiagonalValueComparison source target .absurd .absurd a b := by
  intro _ _ _ _ _ _ _ _ sub revised A B x y
  cases A
  cases B
  obtain ⟨_, _, firstModel, first⟩ := left.at_replay sub .absurd x
  obtain ⟨_, _, secondModel, second⟩ := right.at_replay revised .absurd y
  cases firstModel
  cases secondModel
  exact ⟨_, 0, .absurd, first.1, second.2⟩

theorem DiagonalValueComparison.universe {source target : SemanticContext n} {a b : Value n}
    (left : StableOperand source (.universe level) a) (codes : DiagonalTypeComparison source target a b) :
    DiagonalValueComparison source target (.universe level) (.universe level) a b := by
  intro _ _ _ _ _ _ _ _ sub revised A B x y
  cases A
  cases B
  obtain ⟨_, _, firstModel, first⟩ := left.at_replay sub .universe x
  obtain ⟨joint, _, compared⟩ := codes sub revised x y
  cases firstModel with
  | sort below =>
    rename_i level
    obtain ⟨_, levelModel⟩ := (universeCodeAt_holds .standard level id _ _).mp first
    have lowered := InterpretedAt.at_level_of_shared_type compared levelModel (.inl rfl)
    exact ⟨_, level + 1, .sort (Nat.lt_succ_self _),
      (universeCodeAt_holds .standard level id _ _).mpr ⟨joint, lowered⟩⟩

theorem StableOperand.code {context : SemanticContext n} {value : Value n}
    (stable : StableOperand context (.universe level) value) : StableType context value := by
  intro _ _ _ _ _ sub
  obtain ⟨_, _, lhs, rhs, _, _, _, _, A, B, model, members⟩ := stable sub
  cases A
  cases B
  cases model with
  | sort below =>
    rename_i level
    obtain ⟨relation, interpreted⟩ := (universeCodeAt_holds .standard level id _ _).mp members
    exact ⟨_, _, relation, level, lhs, rhs, interpreted⟩

theorem StableOperand.natPred {context : SemanticContext n} {value : Value n}
    (stable : StableOperand context .nat (.add1 value)) : StableOperand context .nat value := by
  intro _ _ _ _ _ sub
  obtain ⟨_, _, lhs, rhs, _, _, _, _, A, B, model, members⟩ := stable sub
  cases A
  cases B
  cases model
  cases lhs with
  | add1 left =>
    cases rhs with
    | add1 right =>
      cases members with | add1 member => exact ⟨_, _, left, right, _, _, _, 0, .nat, .nat, .nat, member⟩

theorem DiagonalValueComparison.add1 {source target : SemanticContext n} {a b : Value n}
    (predecessors : DiagonalValueComparison source target .nat .nat a b) :
    DiagonalValueComparison source target .nat .nat (.add1 a) (.add1 b) := by
  intro _ _ _ _ _ _ _ _ sub revised left right lhs rhs
  cases left
  cases right
  cases lhs with
  | add1 lhs =>
    cases rhs with
    | add1 rhs =>
      obtain ⟨_, _, model, member⟩ := predecessors sub revised .nat .nat lhs rhs
      cases model
      exact ⟨_, 0, .nat, RelatedNaturals.add1 member⟩

/-- Compare functions at a common argument. The left function's existing
    interpretation transports its result from the left argument to that
    common argument. -/
theorem DiagonalValueComparison.pi {source target : SemanticContext n}
    {A B f g : Value n} {C D : Closure n}
    (leftStable : StableOperand source (.pi A C) f) (rightStable : StableOperand target (.pi B D) g)
    (types : DiagonalTypeComparison source target (.pi A C) (.pi B D))
    (leftProbe : AppliesClosure C.weaken A.freshNeutral leftBody)
    (rightProbe : AppliesClosure D.weaken B.freshNeutral rightBody)
    (leftApplied : Applies f.weaken A.freshNeutral leftResult)
    (rightApplied : Applies g.weaken B.freshNeutral rightResult)
    (body : DiagonalValueComparison (source.bind A) (target.bind B) leftBody rightBody leftResult rightResult) :
    DiagonalValueComparison source target (.pi A C) (.pi B D) f g := by
  intro _ _ _ _ _ _ _ _ sub revised leftType rightType leftRun rightRun
  cases leftType with
  | pi leftDomain leftClosure =>
    cases rightType with
    | pi rightDomain rightClosure =>
      obtain ⟨_, _, old, memberL⟩ := leftStable.at_replay sub (.pi leftDomain leftClosure) leftRun
      obtain ⟨_, _, new, memberR⟩ := rightStable.at_replay revised (.pi rightDomain rightClosure) rightRun
      obtain ⟨_, level, compared⟩ := types sub revised (.pi leftDomain leftClosure) (.pi rightDomain rightClosure)
      cases old with
      | pi modelL fibersL =>
        rename_i L F
        cases new with
        | pi modelR _fibersR =>
          rename_i R G
          cases compared with
          | pi domain fibers =>
            rename_i J H
            refine ⟨_, level, .pi domain fibers, ?_⟩
            intro _ ρ a b args
            have leftArgs := (InterpretedAt.holds_iff_shared domain modelL (.inl rfl) ρ).mp args
            have rightArgs := (InterpretedAt.holds_iff_shared domain modelR (.inr rfl) ρ).mp args
            have leftSelf := InterpretedAt.transitive modelL (InterpretedAt.symmetric modelL leftArgs) leftArgs
            have rightSelf := InterpretedAt.transitive modelR (InterpretedAt.symmetric modelR rightArgs) rightArgs
            have renamedL := Value.Reevaluates.renameTarget leftDomain ρ
            have renamedR := Value.Reevaluates.renameTarget rightDomain ρ
            have extended := (sub.rename ρ).bind
              ⟨_, _, L.reindex ρ, _, renamedL, renamedL, modelL.reindex ρ, leftSelf⟩
            have extended' := (revised.rename ρ).bind
              ⟨_, _, R.reindex ρ, _, renamedR, renamedR, modelR.reindex ρ, rightSelf⟩
            obtain ⟨_, _, runL, middle, oldMember⟩ := memberL ρ leftArgs
            obtain ⟨_, _, runR, _, _⟩ := memberR ρ rightSelf
            have leftFiber := leftProbe.reevaluates (F.rightApplies leftArgs)
              (.lam ((Closure.Reevaluates.renameTarget leftClosure ρ).underExtension b)) (.neutral (.var 0))
            have rightFiber := rightProbe.reevaluates (G.leftApplies rightSelf)
              (.lam ((Closure.Reevaluates.renameTarget rightClosure ρ).underExtension b)) (.neutral (.var 0))
            have leftValue := leftApplied.reevaluates middle
              ((Value.Reevaluates.renameTarget leftRun ρ).underExtension b) (.neutral (.var 0))
            have rightValue := rightApplied.reevaluates runR
              ((Value.Reevaluates.renameTarget rightRun ρ).underExtension b) (.neutral (.var 0))
            obtain ⟨_, _, bridge, bridgeMember⟩ := body extended extended' leftFiber rightFiber leftValue rightValue
            have oldFiber := fibersL leftArgs
            have atOld := (InterpretedAt.holds_iff_composable oldFiber bridge id).mpr bridgeMember
            have joined := InterpretedAt.transitive oldFiber oldMember atOld
            have same := (F.leftApplies leftArgs).deterministic (H.leftApplies args)
            exact ⟨_, _, runL, runR, (InterpretedAt.holds_iff_shared oldFiber (fibers args) (.inl same) id).mp joined⟩

theorem DiagonalValueComparison.sigma {source target : SemanticContext n}
    {A B p q : Value n} {C D : Closure n}
    (leftStable : StableOperand source (.sigma A C) p) (rightStable : StableOperand target (.sigma B D) q)
    (types : DiagonalTypeComparison source target (.sigma A C) (.sigma B D))
    (leftFirst : ProjectsFirst p a) (rightFirst : ProjectsFirst q b)
    (leftSecond : ProjectsSecond p x) (rightSecond : ProjectsSecond q y)
    (leftApplied : AppliesClosure C a X) (rightApplied : AppliesClosure D b Y)
    (heads : DiagonalValueComparison source target A B a b)
    (tails : DiagonalValueComparison source target X Y x y) :
    DiagonalValueComparison source target (.sigma A C) (.sigma B D) p q := by
  intro _ _ _ _ _ _ _ _ sub revised leftType rightType leftRun rightRun
  cases leftType with
  | sigma leftDomain leftClosure =>
    cases rightType with
    | sigma rightDomain rightClosure =>
      obtain ⟨_, _, old, memberL⟩ := leftStable.at_replay sub (.sigma leftDomain leftClosure) leftRun
      obtain ⟨_, _, new, memberR⟩ := rightStable.at_replay revised (.sigma rightDomain rightClosure) rightRun
      obtain ⟨_, level, compared⟩ := types sub revised (.sigma leftDomain leftClosure) (.sigma rightDomain rightClosure)
      cases old with
      | sigma _model _fibers =>
        rename_i L F
        cases new with
        | sigma _model _fibers =>
          rename_i R G
          cases compared with
          | sigma domain fibers =>
            rename_i J H
            refine ⟨_, level, .sigma domain fibers, ?_⟩
            intro _ ρ
            obtain ⟨_, _, lHead, _, lArgs, _, _, lTail, _, _⟩ := memberL ρ
            obtain ⟨_, _, rHead, _, rArgs, _, _, rTail, _, _⟩ := memberR ρ
            have leftValue := Value.Reevaluates.renameTarget leftRun ρ
            have rightValue := Value.Reevaluates.renameTarget rightRun ρ
            have headL := leftFirst.reevaluates lHead leftValue
            have headR := rightFirst.reevaluates rHead rightValue
            obtain ⟨_, _, headModel, headMember⟩ := heads (sub.rename ρ) (revised.rename ρ)
              (Value.Reevaluates.renameTarget leftDomain ρ) (Value.Reevaluates.renameTarget rightDomain ρ) headL headR
            cases InterpretedAt.unique headModel (domain.reindex ρ)
            have args : J.holds (ρ ∘ id) _ _ := headMember
            have fiberL := leftApplied.reevaluates (F.leftApplies lArgs)
              (.lam (Closure.Reevaluates.renameTarget leftClosure ρ)) headL
            have fiberR := rightApplied.reevaluates (G.leftApplies rArgs)
              (.lam (Closure.Reevaluates.renameTarget rightClosure ρ)) headR
            obtain ⟨_, _, tailModel, tailMember⟩ := tails (sub.rename ρ) (revised.rename ρ)
              fiberL fiberR (leftSecond.reevaluates lTail leftValue) (rightSecond.reevaluates rTail rightValue)
            have same := (F.leftApplies lArgs).deterministic (H.leftApplies args)
            exact ⟨_, _, lHead, rHead, args, _, _, lTail, rTail,
              (InterpretedAt.holds_iff_shared tailModel (fibers args) (.inl same) id).mp tailMember⟩

theorem StableOperand.type {context : SemanticContext n} {A a : Value n}
    (stable : StableOperand context A a) : StableType context A := by
  intro _ _ _ _ _ sub
  obtain ⟨_, _, _, _, member⟩ := stable sub
  exact member.type

theorem StableOperand.apply {context : SemanticContext n} {A f a : Value n}
    (function : StableOperand context (.pi A C) f) (argument : StableOperand context A a)
    (fiber : AppliesClosure C a B) (applied : Applies f a value) : StableOperand context B value := by
  intro _ _ _ _ _ sub
  obtain ⟨_, _, runL, runR, _, _, _, _, left, right, interpreted, member⟩ := function sub
  obtain ⟨_, _, argL, argR, relatedArg⟩ := argument sub
  cases left with
  | pi leftDomain leftClosure =>
    cases right with
    | pi rightDomain rightClosure =>
      cases interpreted with
      | pi domain fibers =>
        rename_i family
        have args := relatedArg.member leftDomain rightDomain domain
        have leftFiber := family.leftApplies args
        have rightFiber := family.rightApplies args
        rw [Closure.rename_id] at leftFiber rightFiber
        obtain ⟨_, _, leftApplied, rightApplied, values⟩ := RelatedCandidate.pi_apply member args
        exact ⟨_, _, applied.reevaluates leftApplied runL argL, applied.reevaluates rightApplied runR argR,
          _, _, _, _, fiber.reevaluates leftFiber (.lam leftClosure) argL,
          fiber.reevaluates rightFiber (.lam rightClosure) argR, fibers args, values⟩

private theorem RelatedOperandAt.openPi {s t : Environment m n} {A f : Value n}
    (function : RelatedOperandAt s t (.pi A C) f) (argument : RelatedValueAt .standard s t A a b)
    (opened : AppliesClosure C.weaken A.freshNeutral B)
    (applied : Applies f.weaken A.freshNeutral v) :
    RelatedOperandAt (s.extend a) (t.extend b) B v := by
  obtain ⟨_, _, runL, runR, _, _, _, _, left, right, interpreted, member⟩ := function
  cases left with
  | pi leftDomain leftClosure =>
    cases right with
    | pi rightDomain rightClosure =>
      cases interpreted with
      | pi domain fibers =>
        rename_i family
        have args := argument.member leftDomain rightDomain domain
        have leftFiber := family.leftApplies args
        have rightFiber := family.rightApplies args
        rw [Closure.rename_id] at leftFiber rightFiber
        obtain ⟨_, _, leftApplied, rightApplied, values⟩ := RelatedCandidate.pi_apply member args
        exact ⟨_, _, applied.reevaluates leftApplied (runL.underExtension a) (.neutral (.var 0)),
          applied.reevaluates rightApplied (runR.underExtension b) (.neutral (.var 0)),
          _, _, _, _,
          opened.reevaluates leftFiber (.lam (leftClosure.underExtension a)) (.neutral (.var 0)),
          opened.reevaluates rightFiber (.lam (rightClosure.underExtension b)) (.neutral (.var 0)),
          fibers args, values⟩

theorem StableOperand.openPi {context : SemanticContext n} {A f : Value n}
    (function : StableOperand context (.pi A C) f)
    (opened : AppliesClosure C.weaken A.freshNeutral B)
    (applied : Applies f.weaken A.freshNeutral value) :
    StableOperand (context.bind A) B value := by
  intro _ s t env env' sub
  cases s with
  | extend =>
    cases t with
    | extend =>
      cases env with
      | extend =>
        cases env' with
        | extend => exact (function sub.beforeBind).openPi sub.bindArgument opened applied

theorem StableOperand.sigmaFields {context : SemanticContext n} {A p : Value n}
    (pair : StableOperand context (.sigma A C) p)
    (head : ProjectsFirst p a) (fiber : AppliesClosure C a B) (tail : ProjectsSecond p b) :
    StableOperand context A a ∧ StableOperand context B b := by
  have fields {m} {s t env env' : Environment m n}
      (sub : RelatedSubstitution .standard context s t env env') :
      RelatedOperandAt s t A a ∧ RelatedOperandAt s t B b := by
    obtain ⟨_, _, runL, runR, _, _, _, _, left, right, interpreted, members⟩ := pair sub
    cases left with
    | sigma leftDomain leftClosure =>
      cases right with
      | sigma rightDomain rightClosure =>
        cases interpreted with
        | sigma domain fibers =>
          rename_i family
          obtain ⟨_, _, leftHead, rightHead, firsts, _, _, leftTail, rightTail, seconds⟩ :=
            RelatedCandidate.sigma_project members
          have firstL := head.reevaluates leftHead runL
          have firstR := head.reevaluates rightHead runR
          have atL := family.leftApplies firsts
          have atR := family.rightApplies firsts
          rw [Closure.rename_id] at atL atR
          exact ⟨⟨_, _, firstL, firstR, _, _, _, _, leftDomain, rightDomain, domain, firsts⟩,
            ⟨_, _, tail.reevaluates leftTail runL, tail.reevaluates rightTail runR, _, _, _, _,
              fiber.reevaluates atL (.lam leftClosure) firstL, fiber.reevaluates atR (.lam rightClosure) firstR,
              fibers firsts, seconds⟩⟩
  exact ⟨fun sub => (fields sub).1, fun sub => (fields sub).2⟩

theorem StableOperand.projectFirst {context : SemanticContext n} {A p a : Value n}
    (pair : StableOperand context (.sigma A C) p) (projection : ProjectsFirst p a) :
    StableOperand context A a :=
  fun sub => (pair sub).first projection

theorem DiagonalTypeComparison.piDomain {source target : SemanticContext n} {A B : Value n} {C D : Closure n}
    (first : StableType source (.pi A C)) (second : StableType target (.pi B D))
    (types : DiagonalTypeComparison source target (.pi A C) (.pi B D)) :
    DiagonalTypeComparison source target A B := by
  intro _ _ _ _ _ _ sub revised left right
  obtain ⟨_, _, _, _, lhs, _, _⟩ := first sub
  obtain ⟨_, _, _, _, rhs, _, _⟩ := second revised
  cases lhs with
  | pi domainL closureL =>
    cases rhs with
    | pi domainR closureR =>
      cases left.deterministic domainL
      cases right.deterministic domainR
      obtain ⟨_, _, model⟩ := types sub revised (.pi domainL closureL) (.pi domainR closureR)
      cases model with
      | pi domain _ => exact ⟨_, _, domain⟩

theorem DiagonalTypeComparison.sigmaDomain {source target : SemanticContext n}
    {A B : Value n} {C D : Closure n}
    (leftStable : StableType source (.sigma A C)) (rightStable : StableType target (.sigma B D))
    (types : DiagonalTypeComparison source target (.sigma A C) (.sigma B D)) :
    DiagonalTypeComparison source target A B := by
  intro _ _ _ _ _ _ sub revised left right
  obtain ⟨_, _, _, _, typeL, _, _⟩ := leftStable sub
  obtain ⟨_, _, _, _, typeR, _, _⟩ := rightStable revised
  cases typeL with
  | sigma domainL closureL =>
    cases typeR with
    | sigma domainR closureR =>
      cases left.deterministic domainL
      cases right.deterministic domainR
      obtain ⟨_, _, interpreted⟩ := types sub revised (.sigma domainL closureL) (.sigma domainR closureR)
      cases interpreted with
      | sigma domain _ => exact ⟨_, _, domain⟩

theorem DiagonalTypeComparison.openPi {source target : SemanticContext n}
    {A B : Value n} {C D : Closure n}
    (leftStable : StableType source (.pi A C)) (rightStable : StableType target (.pi B D))
    (types : DiagonalTypeComparison source target (.pi A C) (.pi B D))
    (leftProbe : AppliesClosure C.weaken A.freshNeutral X)
    (rightProbe : AppliesClosure D.weaken B.freshNeutral Y) :
    DiagonalTypeComparison (source.bind A) (target.bind B) X Y := by
  intro _ s leftEnv rightEnv _ _ sub revised left right
  cases s with
  | extend _ arg =>
    cases leftEnv with
    | extend =>
      cases rightEnv with
      | extend =>
        obtain ⟨_, _, _, _, typeL, _, _⟩ := leftStable sub.beforeBind
        obtain ⟨_, _, _, _, typeR, _, _⟩ := rightStable revised.beforeBind
        cases typeL with
        | pi domainL closureL =>
          cases typeR with
          | pi domainR closureR =>
            obtain ⟨_, _, interpreted⟩ := types sub.beforeBind revised.beforeBind
              (.pi domainL closureL) (.pi domainR closureR)
            cases interpreted with
            | pi domain fibers =>
              rename_i family
              obtain ⟨_, _, _, _, leftActual, _, model, member⟩ := sub.bindArgument
              cases domainL.deterministic leftActual
              have args := (InterpretedAt.holds_iff_shared model domain (.inl rfl) id).mp member
              have atL := family.leftApplies args
              have atR := family.rightApplies args
              rw [Closure.rename_id] at atL atR
              cases left.deterministic (leftProbe.reevaluates atL
                (.lam (closureL.underExtension arg)) (.neutral (.var 0)))
              cases right.deterministic (rightProbe.reevaluates atR
                (.lam (closureR.underExtension arg)) (.neutral (.var 0)))
              exact ⟨_, _, fibers args⟩

theorem DiagonalTypeComparison.sigmaFiber {source target : SemanticContext n}
    {A B a b : Value n} {C D : Closure n}
    (leftStable : StableType source (.sigma A C)) (rightStable : StableType target (.sigma B D))
    (types : DiagonalTypeComparison source target (.sigma A C) (.sigma B D))
    (firstL : StableOperand source A a) (firstR : StableOperand target B b)
    (heads : DiagonalValueComparison source target A B a b)
    (leftApplied : AppliesClosure C a X) (rightApplied : AppliesClosure D b Y) :
    DiagonalTypeComparison source target X Y := by
  intro _ _ _ _ _ _ sub revised left right
  obtain ⟨_, _, _, _, typeL, _, _⟩ := leftStable sub
  obtain ⟨_, _, _, _, typeR, _, _⟩ := rightStable revised
  obtain ⟨_, _, headL, _, _⟩ := firstL sub
  obtain ⟨_, _, headR, _, _⟩ := firstR revised
  cases typeL with
  | sigma domainL closureL =>
    cases typeR with
    | sigma domainR closureR =>
      obtain ⟨_, _, interpreted⟩ := types sub revised (.sigma domainL closureL) (.sigma domainR closureR)
      obtain ⟨_, _, headModel, headMember⟩ := heads sub revised domainL domainR headL headR
      cases interpreted with
      | sigma domain fibers =>
        rename_i family
        cases InterpretedAt.unique domain headModel
        have atL := family.leftApplies headMember
        have atR := family.rightApplies headMember
        rw [Closure.rename_id] at atL atR
        cases left.deterministic (leftApplied.reevaluates atL (.lam closureL) headL)
        cases right.deterministic (rightApplied.reevaluates atR (.lam closureR) headR)
        exact ⟨_, _, fibers headMember⟩

/-- Applying comparable codomains to the same value gives comparable
    fibers. The argument is replayed once at the shared substitution. -/
theorem DiagonalTypeComparison.piFiber {source target : SemanticContext n}
    {A D a : Value n} {C E : Closure n}
    (sourceStable : StableType source (.pi A C)) (targetStable : StableType target (.pi D E))
    (types : DiagonalTypeComparison source target (.pi A C) (.pi D E))
    (argument : StableOperand source A a)
    (sourceApplied : AppliesClosure C a X) (targetApplied : AppliesClosure E a Y) :
    DiagonalTypeComparison source target X Y := by
  intro _ _ _ _ _ _ sub revised left right
  obtain ⟨_, _, _, _, sourceType, _, _⟩ := sourceStable sub
  obtain ⟨_, _, _, _, targetType, _, _⟩ := targetStable revised
  obtain ⟨_, _, argReplay, _, _⟩ := argument sub
  cases sourceType with
  | pi domainL closureL =>
    cases targetType with
    | pi domainR closureR =>
      obtain ⟨_, _, interpreted⟩ := types sub revised (.pi domainL closureL) (.pi domainR closureR)
      cases interpreted with
      | pi domain fibers =>
        rename_i family
        obtain ⟨_, _, argModel, member⟩ := argument.at_replay sub domainL argReplay
        have args := (InterpretedAt.holds_iff_shared argModel domain (.inl rfl) id).mp member
        have atL := family.leftApplies args
        have atR := family.rightApplies args
        rw [Closure.rename_id] at atL atR
        cases left.deterministic (sourceApplied.reevaluates atL (.lam closureL) argReplay)
        cases right.deterministic (targetApplied.reevaluates atR (.lam closureR) argReplay)
        exact ⟨_, _, fibers args⟩

theorem DiagonalTypeComparison.symm {source target : SemanticContext n} {A B : Value n}
    (types : DiagonalTypeComparison source target A B) : DiagonalTypeComparison target source B A := by
  intro _ _ _ _ _ _ revised sub right left
  obtain ⟨relation, level, model⟩ := types sub revised left right
  exact ⟨relation.flip, level, InterpretedAt.flip model⟩

theorem DiagonalTypeComparison.trans {context : SemanticContext n}
    {A B C : Value n} (first : DiagonalTypeComparison context context A B)
    (second : DiagonalTypeComparison context context B C) (stable : StableType context B) :
    DiagonalTypeComparison context context A C := by
  intro _ _ _ _ _ _ sub revised left right
  obtain ⟨_, _, _, _, type, _, _⟩ := stable sub
  obtain ⟨_, i, leftPair⟩ := first sub sub left type
  obtain ⟨_, j, rightPair⟩ := second sub revised type right
  obtain ⟨joined, modeled⟩ := (leftPair.raise (Nat.le_max_left i j)).compose
    (rightPair.raise (Nat.le_max_right i j))
  exact ⟨joined, max i j, modeled⟩

theorem DiagonalValueComparison.symm {source target : SemanticContext n} {A B a b : Value n}
    (values : DiagonalValueComparison source target A B a b) : DiagonalValueComparison target source B A b a := by
  intro _ _ _ _ _ _ _ _ revised sub right left atB atA
  obtain ⟨relation, level, model, member⟩ := values sub revised left right atA atB
  exact ⟨relation.flip, level, InterpretedAt.flip model, member⟩

theorem DiagonalValueComparison.universes {source target : SemanticContext n} {a b : Value n}
    (stable : StableOperand source (.universe i) a)
    (types : DiagonalTypeComparison source target (.universe i) (.universe j))
    (codes : DiagonalTypeComparison source target a b) :
    DiagonalValueComparison source target (.universe i) (.universe j) a b := by
  intro _ _ _ _ _ _ _ _ sub revised lhs rhs x y
  cases lhs
  cases rhs
  obtain ⟨_, _, modeled⟩ := types sub revised .universe .universe
  have same : i = j := by cases modeled; rfl
  cases same
  exact DiagonalValueComparison.universe stable codes sub revised .universe .universe x y

end Tartlet.Proofs
