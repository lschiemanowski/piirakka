import Tartlet.Proofs.QuoteComparison

/-!
# Comparing applications and projections

A blocked application stores its argument at the domain of the saved
function type. With interpretations for the function and argument, the
application can be compared after substitution even if it no longer
blocks. The projections use the analogous interpretation for pairs.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

/-- The source row for a reflected variable identifies its lexical
    value with the corresponding entry in either substitution. -/
theorem StableOperand.variable {context : SemanticContext n} {slot : Fin n} {stored : Value n}
    (lookup : context.values.lookup slot = .neutral stored (.var slot)) :
    StableOperand context (context.types.lookup slot) (.neutral stored (.var slot)) := by
  intro _ _ _ _ _ sub
  have left := sub.leftReevaluation.lookup slot
  have right := sub.rightReevaluation.lookup slot
  rw [lookup] at left right
  exact ⟨_, _, left, right, sub.lookup slot⟩

theorem DiagonalValueComparison.variable {source target : SemanticContext n} {slot : Fin n}
    {stored stored' : Value n}
    (lookup : source.values.lookup slot = .neutral stored (.var slot))
    (types : DiagonalTypeComparison source target (source.types.lookup slot) (target.types.lookup slot)) :
    DiagonalValueComparison source target (source.types.lookup slot) (target.types.lookup slot)
      (.neutral stored (.var slot)) (.neutral stored' (.var slot)) := by
  apply DiagonalValueComparison.same_replay (StableOperand.variable lookup) types
  intro _ _ _ _ left right
  cases left with
  | neutral first =>
    cases right with
    | neutral second => exact first.deterministic second

/-- Compare corresponding applications. This includes replays of a
    blocked application whose head evaluates to a lambda. -/
theorem DiagonalValueComparison.app {source target : SemanticContext n} {A B f g a b : Value n}
    {C D : Closure n}
    (functionL : StableOperand source (.pi A C) f) (functionR : StableOperand target (.pi B D) g)
    (argumentL : StableOperand source A a) (argumentR : StableOperand target B b)
    (functions : DiagonalValueComparison source target (.pi A C) (.pi B D) f g)
    (arguments : DiagonalValueComparison source target A B a b)
    (typeL : AppliesClosure C a X) (typeR : AppliesClosure D b Y)
    (runL : Applies f a x) (runR : Applies g b y) :
    DiagonalValueComparison source target X Y x y := by
  intro _ _ _ _ _ _ _ _ sub revised left right atX atY
  obtain ⟨_, _, fnL, _, _, _, _, _, tyL, _, _, _⟩ := functionL sub
  obtain ⟨_, _, fnR, _, _, _, _, _, tyR, _, _, _⟩ := functionR revised
  obtain ⟨_, _, argL, _, _⟩ := argumentL sub
  obtain ⟨_, _, argR, _, _⟩ := argumentR revised
  cases tyL with
  | pi domainL closureL =>
    cases tyR with
    | pi domainR closureR =>
      obtain ⟨_, _, model, member⟩ := functions sub revised (.pi domainL closureL) (.pi domainR closureR) fnL fnR
      obtain ⟨_, _, argType, argMember⟩ := arguments sub revised domainL domainR argL argR
      cases model with
      | pi domain fibers =>
        rename_i family
        cases InterpretedAt.unique domain argType
        obtain ⟨_, _, appliedL, appliedR, results⟩ := RelatedCandidate.pi_apply member argMember
        have fiberL := family.leftApplies argMember
        have fiberR := family.rightApplies argMember
        rw [Closure.rename_id] at fiberL fiberR
        cases left.deterministic (typeL.reevaluates fiberL (.lam closureL) argL)
        cases right.deterministic (typeR.reevaluates fiberR (.lam closureR) argR)
        cases atX.deterministic (runL.reevaluates appliedL fnL argL)
        cases atY.deterministic (runR.reevaluates appliedR fnR argR)
        exact ⟨_, _, fibers argMember, results⟩

theorem DiagonalValueComparison.car {source target : SemanticContext n} {A B p q : Value n}
    {C D : Closure n}
    (pairL : StableOperand source (.sigma A C) p) (pairR : StableOperand target (.sigma B D) q)
    (pairs : DiagonalValueComparison source target (.sigma A C) (.sigma B D) p q)
    (firstL : ProjectsFirst p a) (firstR : ProjectsFirst q b) :
    DiagonalValueComparison source target A B a b := by
  intro _ _ _ _ _ _ _ _ sub revised left right atA atB
  obtain ⟨_, _, lhs, _, _, _, _, _, tyL, _, _, _⟩ := pairL sub
  obtain ⟨_, _, rhs, _, _, _, _, _, tyR, _, _, _⟩ := pairR revised
  cases tyL with
  | sigma domainL closureL =>
    cases tyR with
    | sigma domainR closureR =>
      cases left.deterministic domainL
      cases right.deterministic domainR
      obtain ⟨_, _, model, member⟩ := pairs sub revised (.sigma domainL closureL) (.sigma domainR closureR) lhs rhs
      cases model with
      | sigma domain _ =>
        obtain ⟨_, _, projectedL, projectedR, heads, _, _, _, _, _⟩ := RelatedCandidate.sigma_project member
        cases atA.deterministic (firstL.reevaluates projectedL lhs)
        cases atB.deterministic (firstR.reevaluates projectedR rhs)
        exact ⟨_, _, domain, heads⟩

theorem DiagonalValueComparison.cdr {source target : SemanticContext n} {A B p q : Value n}
    {C D : Closure n}
    (pairL : StableOperand source (.sigma A C) p) (pairR : StableOperand target (.sigma B D) q)
    (pairs : DiagonalValueComparison source target (.sigma A C) (.sigma B D) p q)
    (firstL : ProjectsFirst p a) (firstR : ProjectsFirst q b)
    (typeL : AppliesClosure C a X) (typeR : AppliesClosure D b Y)
    (secondL : ProjectsSecond p x) (secondR : ProjectsSecond q y) :
    DiagonalValueComparison source target X Y x y := by
  intro _ _ _ _ _ _ _ _ sub revised left right atX atY
  obtain ⟨_, _, lhs, _, _, _, _, _, tyL, _, _, _⟩ := pairL sub
  obtain ⟨_, _, rhs, _, _, _, _, _, tyR, _, _, _⟩ := pairR revised
  cases tyL with
  | sigma domainL closureL =>
    cases tyR with
    | sigma domainR closureR =>
      obtain ⟨_, _, model, member⟩ := pairs sub revised (.sigma domainL closureL) (.sigma domainR closureR) lhs rhs
      cases model with
      | sigma _ fibers =>
        rename_i family
        obtain ⟨_, _, projectedL, projectedR, heads, _, _, tailL, tailR, tails⟩ :=
          RelatedCandidate.sigma_project member
        have fiberL := family.leftApplies heads
        have fiberR := family.rightApplies heads
        rw [Closure.rename_id] at fiberL fiberR
        cases left.deterministic (typeL.reevaluates fiberL (.lam closureL) (firstL.reevaluates projectedL lhs))
        cases right.deterministic (typeR.reevaluates fiberR (.lam closureR) (firstR.reevaluates projectedR rhs))
        cases atX.deterministic (secondL.reevaluates tailL lhs)
        cases atY.deterministic (secondR.reevaluates tailR rhs)
        exact ⟨_, _, fibers heads, tails⟩

/-- Comparison of values at universes also compares the types they denote. -/
theorem DiagonalValueComparison.codes {source target : SemanticContext n} {A B : Value n}
    (values : DiagonalValueComparison source target (.universe i) (.universe j) A B) :
    DiagonalTypeComparison source target A B := by
  intro _ _ _ _ _ _ sub revised left right
  obtain ⟨_, _, model, member⟩ := values sub revised .universe .universe left right
  cases model with
  | sort below =>
    rename_i level
    obtain ⟨candidate, interpreted⟩ := (universeCodeAt_holds .standard level id _ _).mp member
    exact ⟨candidate, level, interpreted⟩

/-- The model can compare motives at one bound while their source
    eliminators retain their separately inferred universe levels. -/
def DiagonalMotiveComparison (source target : SemanticContext n) (A B F G : Value n) (level : Nat) : Prop :=
  ∀ {m} {s leftEnv rightEnv : Environment m n} {X Y f g : Value m} {domain : RelatedCandidate X Y} {domainLevel : Nat},
    RelatedSubstitution .standard source s s leftEnv leftEnv →
    RelatedSubstitution .standard target s s rightEnv rightEnv →
    Value.Reevaluates s A X → Value.Reevaluates s B Y →
    Value.Reevaluates s F f → Value.Reevaluates s G g →
    InterpretedAt .standard domainLevel domain → RelatedMotive .standard domain level f g

theorem DiagonalMotiveComparison.of_values {source target : SemanticContext n} {A B F G : Value n}
    (values : DiagonalValueComparison source target (.pi A (.constant (.universe level)))
      (.pi B (.constant (.universe level))) F G) :
    DiagonalMotiveComparison source target A B F G level := by
  intro _ _ _ _ _ _ _ _ domain domainLevel sub revised left right motiveL motiveR model
  obtain ⟨_, _, interpreted, member⟩ := values sub revised
    (.pi left (.syntax (.extend .empty .universe))) (.pi right (.syntax (.extend .empty .universe))) motiveL motiveR
  have expected : InterpretedAt .standard (max domainLevel (level + 1))
      (domain.pi (motiveCodomains .standard level domain)) :=
    .pi (InterpretedAt.raise model (Nat.le_max_left _ _))
      (fun _ => .sort (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)))
  cases InterpretedAt.unique interpreted expected
  exact @member

private theorem StableOperand.replay {source : SemanticContext n} {A a : Value n}
    (stable : StableOperand source A a) (sub : RelatedSubstitution .standard source s s env env) :
    ∃ X x, Value.Reevaluates s A X ∧ Value.Reevaluates s a x := by
  obtain ⟨_, _, run, _, _, _, _, _, type, _, _, _⟩ := stable sub
  exact ⟨_, _, type, run⟩

theorem DiagonalValueComparison.indNat {source target : SemanticContext n}
    {a b F G base base' step step' Z Z' X Y x y : Value n}
    (targetL : StableOperand source .nat a) (targetR : StableOperand target .nat b)
    (motiveL : StableOperand source (.pi .nat (.constant (.universe i))) F)
    (motiveR : StableOperand target (.pi .nat (.constant (.universe j))) G)
    (baseL : StableOperand source Z base) (baseR : StableOperand target Z' base')
    (stepL : StableOperand source (indNatStepType F) step)
    (stepR : StableOperand target (indNatStepType G) step')
    (targets : DiagonalValueComparison source target .nat .nat a b)
    (motives : DiagonalMotiveComparison source target .nat .nat F G level)
    (bases : DiagonalValueComparison source target Z Z' base base')
    (steps : DiagonalValueComparison source target (indNatStepType F) (indNatStepType G) step step')
    (zeroL : Applies F .zero Z) (zeroR : Applies G .zero Z')
    (typeL : Applies F a X) (typeR : Applies G b Y)
    (runL : Inducts a F base step i x) (runR : Inducts b G base' step' j y) :
    DiagonalValueComparison source target X Y x y := by
  intro _ _ _ _ _ _ _ _ sub revised left right atX atY
  obtain ⟨_, _, _, replayA⟩ := targetL.replay sub
  obtain ⟨_, _, _, replayB⟩ := targetR.replay revised
  obtain ⟨_, f, _, replayF⟩ := motiveL.replay sub
  obtain ⟨_, g, _, replayG⟩ := motiveR.replay revised
  obtain ⟨_, _, replayZeroL, replayBaseL⟩ := baseL.replay sub
  obtain ⟨_, _, replayZeroR, replayBaseR⟩ := baseR.replay revised
  obtain ⟨_, _, _, replayStepL⟩ := stepL.replay sub
  obtain ⟨_, _, _, replayStepR⟩ := stepR.replay revised
  obtain ⟨_, _, naturalModel, numbers⟩ := targets sub revised .nat .nat replayA replayB
  cases naturalModel
  have motive : RelatedMotive .standard RelatedCandidate.nat level f g :=
    motives sub revised .nat .nat replayF replayG (.nat (level := 0))
  have baseTypeL := motive.leftApplies id RelatedNaturals.zero
  have baseTypeR := motive.rightApplies id RelatedNaturals.zero
  have resultTypeL := motive.leftApplies id numbers
  have resultTypeR := motive.rightApplies id numbers
  rw [Value.rename_id] at baseTypeL baseTypeR resultTypeL resultTypeR
  cases replayZeroL.deterministic (zeroL.reevaluates baseTypeL replayF .zero)
  cases replayZeroR.deterministic (zeroR.reevaluates baseTypeR replayG .zero)
  obtain ⟨_, _, baseModel, atZero⟩ := bases sub revised
    (zeroL.reevaluates baseTypeL replayF .zero) (zeroR.reevaluates baseTypeR replayG .zero) replayBaseL replayBaseR
  cases InterpretedAt.unique baseModel (motive.fiberInterpreted id .zero)
  obtain ⟨_, _, stepModel, atStep⟩ := steps sub revised
    (RelatedMotive.stepTypeReplay replayF) (RelatedMotive.stepTypeReplay replayG) replayStepL replayStepR
  cases InterpretedAt.unique stepModel motive.inductionStep
  obtain ⟨_, _, lhs, rhs, member⟩ := motive.inductsAtLevels (leftLevel := i) (rightLevel := j) atZero atStep numbers
  cases left.deterministic (typeL.reevaluates resultTypeL replayF replayA)
  cases right.deterministic (typeR.reevaluates resultTypeR replayG replayB)
  cases atX.deterministic (runL.reevaluates lhs replayA replayF replayBaseL replayStepL)
  cases atY.deterministic (runR.reevaluates rhs replayB replayG replayBaseR replayStepR)
  exact ⟨_, _, motive.fiberInterpreted id numbers, member⟩

theorem DiagonalValueComparison.replace {source target : SemanticContext n}
    {A B a b c d p q F G base base' Z Z' X Y x y : Value n}
    (proofL : StableOperand source (.eq A a b) p) (proofR : StableOperand target (.eq B c d) q)
    (motiveL : StableOperand source (.pi A (.constant (.universe i))) F)
    (motiveR : StableOperand target (.pi B (.constant (.universe j))) G)
    (baseL : StableOperand source Z base) (baseR : StableOperand target Z' base')
    (proofs : DiagonalValueComparison source target (.eq A a b) (.eq B c d) p q)
    (motives : DiagonalMotiveComparison source target A B F G level)
    (bases : DiagonalValueComparison source target Z Z' base base')
    (startL : Applies F a Z) (startR : Applies G c Z')
    (endL : Applies F b X) (endR : Applies G d Y)
    (runL : Transports p F base i x) (runR : Transports q G base' j y) :
    DiagonalValueComparison source target X Y x y := by
  intro _ _ _ _ _ _ _ _ sub revised left right atX atY
  obtain ⟨_, _, typeL, replayP⟩ := proofL.replay sub
  obtain ⟨_, _, typeR, replayQ⟩ := proofR.replay revised
  obtain ⟨_, f, _, replayF⟩ := motiveL.replay sub
  obtain ⟨_, g, _, replayG⟩ := motiveR.replay revised
  obtain ⟨_, _, replayBaseTypeL, replayBaseL⟩ := baseL.replay sub
  obtain ⟨_, _, replayBaseTypeR, replayBaseR⟩ := baseR.replay revised
  cases typeL with
  | eq carrierL firstL lastL =>
    cases typeR with
    | eq carrierR firstR lastR =>
      obtain ⟨_, _, model, members⟩ := proofs sub revised
        (.eq carrierL firstL lastL) (.eq carrierR firstR lastR) replayP replayQ
      cases model with
      | eq domainModel initial final =>
        rename_i domain
        have motive : RelatedMotive .standard domain level f g :=
          motives sub revised carrierL carrierR replayF replayG domainModel
        have baseTypeL := motive.leftApplies id initial
        have baseTypeR := motive.rightApplies id initial
        have resultTypeL := motive.leftApplies id final
        have resultTypeR := motive.rightApplies id final
        rw [Value.rename_id] at baseTypeL baseTypeR resultTypeL resultTypeR
        cases replayBaseTypeL.deterministic (startL.reevaluates baseTypeL replayF firstL)
        cases replayBaseTypeR.deterministic (startR.reevaluates baseTypeR replayG firstR)
        obtain ⟨_, _, baseModel, atBase⟩ := bases sub revised
          (startL.reevaluates baseTypeL replayF firstL) (startR.reevaluates baseTypeR replayG firstR)
          replayBaseL replayBaseR
        cases InterpretedAt.unique baseModel (motive.fiberInterpreted id initial)
        change EqualityEvidence _ _ _ _ _ _ _ _ _ at members
        simp only [Value.rename_id] at members
        obtain ⟨_, _, lhs, rhs, results⟩ :=
          motive.transportsAtLevels (leftLevel := i) (rightLevel := j) members atBase
        cases left.deterministic (endL.reevaluates resultTypeL replayF lastL)
        cases right.deterministic (endR.reevaluates resultTypeR replayG lastR)
        cases atX.deterministic (runL.reevaluates lhs replayP replayF replayBaseL)
        cases atY.deterministic (runR.reevaluates rhs replayQ replayG replayBaseR)
        exact ⟨_, _, motive.fiberInterpreted id final, results⟩

theorem DiagonalValueComparison.indAbsurd {source target : SemanticContext n} {A B : Value n}
    {p q : Neutral n} {i j : Nat}
    (absurdL : StableOperand source .absurd (.neutral .absurd p))
    (absurdR : StableOperand target .absurd (.neutral .absurd q))
    (types : DiagonalTypeComparison source target A B) :
    DiagonalValueComparison source target A B
      (.neutral A (.indAbsurd p ⟨.universe i, A⟩ i)) (.neutral B (.indAbsurd q ⟨.universe j, B⟩ j)) := by
  intro _ _ _ _ _ _ _ _ sub revised left right atX atY
  obtain ⟨_, _, _, replayP⟩ := absurdL.replay sub
  obtain ⟨_, _, _, replayQ⟩ := absurdR.replay revised
  obtain ⟨_, _, leftModel, leftMember⟩ := absurdL.at_replay sub .absurd replayP
  obtain ⟨_, _, rightModel, rightMember⟩ := absurdR.at_replay revised .absurd replayQ
  cases leftModel
  cases rightModel
  have absurdLeft := leftMember.1
  have absurdRight := rightMember.2
  cases absurdLeft with
  | neutral leftRead =>
    cases absurdRight with
    | neutral rightRead =>
      cases replayP with
      | neutral leftResumed =>
        cases replayQ with
        | neutral rightResumed =>
          obtain ⟨joint, level, model⟩ := types sub revised left right
          obtain ⟨_, _, lhs, rhs, equal⟩ := joint.typesAgree
          have spines := NeutralsAgree.indAbsurd (i := i) (j := j) leftRead rightRead
            (A := ⟨.universe i, _⟩) (B := ⟨.universe j, _⟩) ⟨_, _, .universe i lhs, .universe j rhs, equal⟩
          cases atX.deterministic (.neutral (.indAbsurd leftResumed left))
          cases atY.deterministic (.neutral (.indAbsurd rightResumed right))
          exact ⟨joint, level, model, joint.reflectAtIdentity spines⟩

/-- The compared inhabitants determine a comparison at their carriers. -/
theorem DiagonalValueComparison.types {source target : SemanticContext n} {A B a b : Value n}
    (first : StableOperand source A a) (second : StableOperand target B b)
    (values : DiagonalValueComparison source target A B a b) :
    DiagonalTypeComparison source target A B := by
  intro _ _ _ _ _ _ sub revised left right
  obtain ⟨_, _, _, runL⟩ := first.replay sub
  obtain ⟨_, _, _, runR⟩ := second.replay revised
  obtain ⟨joint, level, model, _⟩ := values sub revised left right runL runR
  exact ⟨joint, level, model⟩

theorem DiagonalTypeComparison.equalityCarrier {source target : SemanticContext n} {A B a b c d : Value n}
    (first : StableType source (.eq A a b)) (second : StableType target (.eq B c d))
    (types : DiagonalTypeComparison source target (.eq A a b) (.eq B c d)) :
    DiagonalTypeComparison source target A B := by
  intro _ _ _ _ _ _ sub revised left right
  obtain ⟨_, _, _, _, lhs, _, _⟩ := first sub
  obtain ⟨_, _, _, _, rhs, _, _⟩ := second revised
  cases lhs with
  | eq carrierL firstL lastL =>
    cases rhs with
    | eq carrierR firstR lastR =>
      cases left.deterministic carrierL
      cases right.deterministic carrierR
      obtain ⟨_, _, model⟩ := types sub revised (.eq carrierL firstL lastL) (.eq carrierR firstR lastR)
      cases model with
      | eq domain _ _ => exact ⟨_, _, domain⟩

theorem DiagonalTypeComparison.equalityLeft {source target : SemanticContext n} {A B a b c d : Value n}
    (first : StableType source (.eq A a b)) (second : StableType target (.eq B c d))
    (types : DiagonalTypeComparison source target (.eq A a b) (.eq B c d)) :
    DiagonalValueComparison source target A B a c := by
  intro _ _ _ _ _ _ _ _ sub revised left right atA atC
  obtain ⟨_, _, _, _, lhs, _, _⟩ := first sub
  obtain ⟨_, _, _, _, rhs, _, _⟩ := second revised
  cases lhs with
  | eq carrierL firstL lastL =>
    cases rhs with
    | eq carrierR firstR lastR =>
      cases left.deterministic carrierL
      cases right.deterministic carrierR
      cases atA.deterministic firstL
      cases atC.deterministic firstR
      obtain ⟨_, _, model⟩ := types sub revised (.eq carrierL firstL lastL) (.eq carrierR firstR lastR)
      cases model with
      | eq domain member _ => exact ⟨_, _, domain, member⟩

theorem DiagonalTypeComparison.equalityRight {source target : SemanticContext n} {A B a b c d : Value n}
    (first : StableType source (.eq A a b)) (second : StableType target (.eq B c d))
    (types : DiagonalTypeComparison source target (.eq A a b) (.eq B c d)) :
    DiagonalValueComparison source target A B b d := by
  intro _ _ _ _ _ _ _ _ sub revised left right atB atD
  obtain ⟨_, _, _, _, lhs, _, _⟩ := first sub
  obtain ⟨_, _, _, _, rhs, _, _⟩ := second revised
  cases lhs with
  | eq carrierL firstL lastL =>
    cases rhs with
    | eq carrierR firstR lastR =>
      cases left.deterministic carrierL
      cases right.deterministic carrierR
      cases atB.deterministic lastL
      cases atD.deterministic lastR
      obtain ⟨_, _, model⟩ := types sub revised (.eq carrierL firstL lastL) (.eq carrierR firstR lastR)
      cases model with
      | eq domain _ member => exact ⟨_, _, domain, member⟩

theorem StableOperand.raiseMotive {source : SemanticContext n} {A F : Value n}
    (stable : StableOperand source (.pi A (.constant (.universe i))) F) (bound : i ≤ j) :
    StableOperand source (.pi A (.constant (.universe j))) F := by
  intro _ s t _ _ sub
  obtain ⟨_, _, runL, runR, _, _, _, _, typeL, typeR, model, member⟩ := stable sub
  cases typeL with
  | pi leftDomain leftCodomain =>
    cases typeR with
    | pi rightDomain rightCodomain =>
      have fixedL : Closure.Reevaluates s (.constant (.universe i)) (.constant (.universe i)) :=
        .syntax (.extend .empty .universe)
      have fixedR : Closure.Reevaluates t (.constant (.universe i)) (.constant (.universe i)) :=
        .syntax (.extend .empty .universe)
      cases leftCodomain.deterministic fixedL
      cases rightCodomain.deterministic fixedR
      cases model with
      | pi domainModel _fibers =>
        rename_i domain family
        have oldModel : InterpretedAt .standard (max _ (i + 1))
            (domain.pi (motiveCodomains .standard i domain)) :=
          .pi (InterpretedAt.raise domainModel (Nat.le_max_left _ _))
            (fun _ => .sort (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)))
        have same : domain.pi family = domain.pi (motiveCodomains .standard i domain) :=
          InterpretedAt.unique (.pi domainModel _fibers) oldModel
        rw [same] at member
        have atLevel : InterpretedAt .standard (max _ (j + 1))
            (domain.pi (motiveCodomains .standard j domain)) :=
          .pi (InterpretedAt.raise domainModel (Nat.le_max_left _ _))
            (fun _ => .sort (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)))
        exact ⟨_, _, runL, runR, _, _, _, _, .pi leftDomain (.syntax (.extend .empty .universe)),
          .pi rightDomain (.syntax (.extend .empty .universe)), atLevel, RelatedMotive.raise member bound⟩

theorem DiagonalMotiveComparison.fiber {source target : SemanticContext n} {A B F G a b X Y : Value n}
    (first : StableOperand source A a) (second : StableOperand target B b)
    (firstMotive : StableOperand source (.pi A (.constant (.universe i))) F)
    (secondMotive : StableOperand target (.pi B (.constant (.universe j))) G)
    (arguments : DiagonalValueComparison source target A B a b)
    (motives : DiagonalMotiveComparison source target A B F G level)
    (appliedL : Applies F a X) (appliedR : Applies G b Y) :
    DiagonalTypeComparison source target X Y := by
  intro _ _ _ _ _ _ sub revised left right
  obtain ⟨_, _, typeL, argL⟩ := first.replay sub
  obtain ⟨_, _, typeR, argR⟩ := second.replay revised
  obtain ⟨_, f, _, motiveL⟩ := firstMotive.replay sub
  obtain ⟨_, g, _, motiveR⟩ := secondMotive.replay revised
  obtain ⟨domain, _, model, args⟩ := arguments sub revised typeL typeR argL argR
  have motive : RelatedMotive .standard domain level f g := motives sub revised typeL typeR motiveL motiveR model
  have atL := motive.leftApplies id args
  have atR := motive.rightApplies id args
  rw [Value.rename_id] at atL atR
  cases left.deterministic (appliedL.reevaluates atL motiveL argL)
  cases right.deterministic (appliedR.reevaluates atR motiveR argR)
  exact ⟨_, _, motive.fiberInterpreted id args⟩

theorem DiagonalMotiveComparison.stepType {source target : SemanticContext n} {F G : Value n}
    (first : StableOperand source (.pi .nat (.constant (.universe i))) F)
    (second : StableOperand target (.pi .nat (.constant (.universe j))) G)
    (motives : DiagonalMotiveComparison source target .nat .nat F G level) :
    DiagonalTypeComparison source target (indNatStepType F) (indNatStepType G) := by
  intro _ _ _ _ _ _ sub revised left right
  obtain ⟨_, f, _, replayL⟩ := first.replay sub
  obtain ⟨_, g, _, replayR⟩ := second.replay revised
  cases left.deterministic (RelatedMotive.stepTypeReplay replayL)
  cases right.deterministic (RelatedMotive.stepTypeReplay replayR)
  have motive : RelatedMotive .standard RelatedCandidate.nat level f g :=
    motives sub revised .nat .nat replayL replayR (.nat (level := 0))
  exact ⟨_, _, motive.inductionStep⟩

theorem StableOperand.zero {context : SemanticContext n} : StableOperand context .nat .zero :=
  fun _ => ⟨_, _, .zero, .zero, _, _, RelatedCandidate.nat, 0, .nat, .nat, .nat, .zero⟩

theorem DiagonalValueComparison.zero {source target : SemanticContext n} :
    DiagonalValueComparison source target .nat .nat .zero .zero := by
  intro _ _ _ _ _ _ _ _ _ _ left right atL atR
  cases left
  cases right
  cases atL
  cases atR
  exact ⟨RelatedCandidate.nat, 0, .nat, .zero⟩

/-- Comparisons of motives use the larger of their two declared levels.
    The source readings supply the comparisons of their type-valued bodies. -/
theorem _root_.Tartlet.Semantics.ReadsTerm.comparesMotives {source target : SemanticContext n}
    {A B F G : Value n}
    (left : ReadsTerm (.pi A (.constant (.universe i))) F lhs)
    (right : ReadsTerm (.pi B (.constant (.universe j))) G rhs)
    (leftStable : StableOperand source (.pi A (.constant (.universe i))) F)
    (rightStable : StableOperand target (.pi B (.constant (.universe j))) G)
    (domains : DiagonalTypeComparison source target A B) (same : NormalEq lhs rhs)
    (bindings : BindingComparison source target)
    (quoted : QuotedComparisons (.term source left) (.term target right)) :
    DiagonalMotiveComparison source target A B F G (max i j) := by
  have atLeft : AppliesClosure (Closure.constant (.universe i : Value n)).weaken A.freshNeutral (.universe i) :=
    .beta (.var 1)
  have atRight : AppliesClosure (Closure.constant (.universe j : Value n)).weaken B.freshNeutral (.universe j) :=
    .beta (.var 1)
  cases left with
  | neutral impossible _ => exact impossible.elim
  | lam opened applied body =>
    cases right with
    | neutral impossible _ => exact impossible.elim
    | lam opened' applied' body' =>
      cases opened.deterministic atLeft
      cases opened'.deterministic atRight
      have leftBody : StableOperand (source.bind A) (.universe i) _ := leftStable.openPi atLeft applied
      have rightBody : StableOperand (target.bind B) (.universe j) _ := rightStable.openPi atRight applied'
      cases body with
      | neutral impossible _ => exact impossible.elim
      | «universe» _ code =>
        cases body' with
        | neutral impossible _ => exact impossible.elim
        | «universe» _ code' =>
          have readBodies := quoted.forChildren
            (.functionBody (opened := atLeft) (applied := applied) (body := .universe i code))
            (.functionBody (opened := atRight) (applied := applied') (body := .universe j code'))
          have codes := readBodies.forChildren
            (.universeCode (i := i) (A := code)) (.universeCode (i := j) (A := code'))
          have leftRaised : StableOperand source (.pi A (.constant (.universe (max i j)))) F :=
            leftStable.raiseMotive (Nat.le_max_left i j)
          have rightRaised : StableOperand target (.pi B (.constant (.universe (max i j)))) G :=
            rightStable.raiseMotive (Nat.le_max_right i j)
          have leftProbe : AppliesClosure (Closure.constant (.universe (max i j) : Value n)).weaken
              A.freshNeutral (.universe (max i j)) := .beta (.var 1)
          have rightProbe : AppliesClosure (Closure.constant (.universe (max i j) : Value n)).weaken
              B.freshNeutral (.universe (max i j)) := .beta (.var 1)
          have typeComparison : DiagonalTypeComparison source target
              (.pi A (.constant (.universe (max i j)))) (.pi B (.constant (.universe (max i j)))) :=
            DiagonalTypeComparison.pi leftRaised.type rightRaised.type domains leftProbe rightProbe
              (by
                intro _ _ _ _ _ _ _ _ left right
                cases left
                cases right
                exact ⟨_, max i j + 1, .sort (Nat.lt_succ_self _)⟩)
          intro _ _ _ _ _ _ _ _ _ _ sub revised leftType rightType leftRun rightRun model
          refine DiagonalMotiveComparison.of_values ?_ sub revised leftType rightType leftRun rightRun model
          exact DiagonalValueComparison.pi leftRaised rightRaised typeComparison leftProbe rightProbe applied applied'
            (DiagonalValueComparison.universe (leftRaised.openPi leftProbe applied)
              (code.compares code' same leftBody.code rightBody.code (bindings.bind domains) codes))

end Tartlet.Proofs
