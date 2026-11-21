import Tartlet.Proofs.RuntimeEvaluation

/-!
# Weakening typing origins

Read-back opens a function in a context extended with a fresh
variable. Earlier origins shift their ambient indices. A closure
keeps its lexical typing derivation and its saved slot order.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

theorem DiagonalTypeComparison.weakenAcross {context : SemanticContext n}
    {extended : SemanticContext (n + 1)} {A B addedType : Value n} {added : Value (n + 1)}
    (comparison : DiagonalTypeComparison context context A B)
    (types : extended.types = context.types.weaken.extend addedType.weaken)
    (values : extended.values = context.values.weaken.extend added) :
    DiagonalTypeComparison extended extended A.weaken B.weaken := by
  intro _ s leftEnv rightEnv _ _ sub revised left right
  cases s <;> cases leftEnv <;> cases rightEnv
  exact comparison (sub.beforeExtension types values) (revised.beforeExtension types values)
    (left.pullback A Fin.succ (fun _ => rfl)) (right.pullback B Fin.succ (fun _ => rfl))

private theorem DiagonalValueComparison.weakenAcross {context : SemanticContext n}
    {extended : SemanticContext (n + 1)} {A B a b addedType : Value n} {added : Value (n + 1)}
    (comparison : DiagonalValueComparison context context A B a b)
    (types : extended.types = context.types.weaken.extend addedType.weaken)
    (values : extended.values = context.values.weaken.extend added) :
    DiagonalValueComparison extended extended A.weaken B.weaken a.weaken b.weaken := by
  intro _ s leftEnv rightEnv _ _ _ _ sub revised left right atA atB
  cases s <;> cases leftEnv <;> cases rightEnv
  exact comparison (sub.beforeExtension types values) (revised.beforeExtension types values)
    (left.pullback A Fin.succ (fun _ => rfl)) (right.pullback B Fin.succ (fun _ => rfl))
    (atA.pullback a Fin.succ (fun _ => rfl)) (atB.pullback b Fin.succ (fun _ => rfl))

private theorem OriginEnvironment.weaken {context : SemanticContext n}
    {extended : SemanticContext (n + 1)} {source : SemanticContext slots} {env : Environment n slots}
    (capture : StableCapture source context env)
    (fixed : Environment.Reevaluates context.values env env) (computed : ContextComputation context)
    (weakened : ∀ {slot type}, Value.Reevaluates env (source.types.lookup slot) type →
      RuntimeOrigin extended type.weaken (env.lookup slot).weaken) :
    OriginEnvironment (RuntimeOrigin extended) source env.weaken := by
  intro slot _ runtime
  obtain ⟨_, _, _, _, original, _, _, _⟩ := (capture.atIdentity computed fixed).lookup slot
  cases runtime.deterministic (Value.Reevaluates.renameTarget original Fin.succ)
  simpa only [Environment.weaken, Environment.lookup_rename, Value.weaken] using weakened original

private theorem TerminalOrigin.weaken {A a : Value n} (constant : TerminalOrigin A a) :
    TerminalOrigin A.weaken a.weaken := by
  cases constant <;> constructor

private theorem OperandReplay.weaken {context : SemanticContext n} {extended : SemanticContext (n + 1)}
    {A a : Value n} {added : Value (n + 1)}
    (replay : OperandReplay context A a)
    (values : extended.values = context.values.weaken.extend added) : OperandReplay extended A.weaken a.weaken := by
  constructor
  · rw [values]
    exact replay.type.extendScope added
  · rw [values]
    exact replay.value.extendScope added

local macro "weaken_origin " recursor:ident origin:ident extended:ident
    computed:ident types:ident values:ident : tactic =>
  `(tactic| (
    refine $recursor
      (motive_1 := fun A a _ => RuntimeOrigin $extended A.weaken a.weaken)
      (motive_2 := fun head _ => RuntimeSpine $extended (head.rename Fin.succ))
      (motive_3 := fun A closure level _ => CodeFamilyOrigin
        $extended (RuntimeOrigin $extended) A.weaken closure.weaken level)
      (motive_4 := fun A closure _ => LambdaOrigin
        $extended (RuntimeOrigin $extended) A.weaken closure.weaken)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ $origin
    · intro _ _ constant
      exact .terminal constant.weaken
    · intro _ _ _ _ domain _ _ origin family
      exact .piCode (StableOperand.weakenAcross domain $types $values) origin family
    · intro _ _ _ _ domain _ _ origin family
      exact .sigmaCode (StableOperand.weakenAcross domain $types $values) origin family
    · intro _ _ _ _ carrier _ _ _ origin left right
      exact .equalityCode (StableOperand.weakenAcross carrier $types $values) origin left right
    · intro _ _ spine stable replay _ operands
      exact .neutral (spine.weakenAcross $types $values) (StableOperand.weakenAcross stable $types $values)
        (replay.weaken $values) operands
    · intro _ _ _ _ body
      exact .lambda body
    · intro _ _ _ _ _ pair applied _ _ first second
      exact .pair (StableType.weakenAcross pair $types $values) (applied.rename Fin.succ) first second
    · intro _ _ predecessor
      exact .successor predecessor
    · intro _ _ _ endpoints
      exact .same (DiagonalValueComparison.weakenAcross endpoints $types $values)
    · intro _ _ _ _ before after comparison prior
      exact .converted prior (StableType.weakenAcross before $types $values)
        (StableType.weakenAcross after $types $values) (DiagonalTypeComparison.weakenAcross comparison $types $values)
    · intro _
      exact .var
    · intro _ _ _ _ _ replay head argument
      exact .app head argument (replay.weaken $values)
    · intro _ _ head
      exact .car head
    · intro _ _ head
      exact .cdr head
    · intro _ _ _ _ _ replay head code
      exact .indAbsurd head code (replay.weaken $values)
    · intro _ _ _ _ _ _ _ _ motiveReplay _ baseReplay _ stepReplay head motive base step
      exact .indNat head motive (motiveReplay.weaken $values) base (baseReplay.weaken $values)
        step (stepReplay.weaken $values)
    · intro _ _ _ _ _ _ _ _ motiveReplay _ baseReplay head motive base
      exact .replace head motive (motiveReplay.weaken $values) base (baseReplay.weaken $values)
    · intro _ _ _ _ _ _ _ _ _ capture fixed _ domain replay body comparisons origins
      refine .formed (capture.weakenAcross $types $values) ?_
        (OriginEnvironment.weaken capture fixed $computed origins) domain
        (Value.Reevaluates.renameTarget replay Fin.succ) body comparisons
      rw [($values)]
      exact fixed.extendScope _
    · intro _ level
      exact .universe level
    · intro _ _ motive _ moved
      exact .inductionStep (StableOperand.weakenAcross motive $types $values) moved
    · intro _ _ _ _ motive _ argument _ applied movedMotive movedArg
      exact .inductionHypothesis (StableOperand.weakenAcross motive $types $values) movedMotive
        (StableOperand.weakenAcross argument $types $values) movedArg (applied.rename Fin.succ)
    · intro _ _ _ _ _ _ _ _ _ _ capture fixed _ expected replay opened body comparisons origins
      refine .checked (capture.weakenAcross $types $values) ?_
        (OriginEnvironment.weaken capture fixed $computed origins) expected
        (Value.Reevaluates.renameTarget replay Fin.succ) opened body comparisons
      rw [($values)]
      exact fixed.extendScope _
  ))

set_option maxHeartbeats 600000 in
theorem RuntimeOrigin.weakenAcross {context : SemanticContext n} {extended : SemanticContext (n + 1)}
    {type value addedType : Value n} {added : Value (n + 1)}
    (origin : RuntimeOrigin context type value) (computed : ContextComputation context)
    (types : extended.types = context.types.weaken.extend addedType.weaken)
    (values : extended.values = context.values.weaken.extend added) :
    RuntimeOrigin extended type.weaken value.weaken := by
  weaken_origin RuntimeOrigin.rec origin extended computed types values

set_option maxHeartbeats 600000 in
theorem CodeFamilyOrigin.weakenAcross {context : SemanticContext n} {extended : SemanticContext (n + 1)}
    {type addedType : Value n} {added : Value (n + 1)}
    (origin : CodeFamilyOrigin context (RuntimeOrigin context) type closure level)
    (computed : ContextComputation context)
    (types : extended.types = context.types.weaken.extend addedType.weaken)
    (values : extended.values = context.values.weaken.extend added) :
    CodeFamilyOrigin extended (RuntimeOrigin extended) type.weaken closure.weaken level := by
  weaken_origin RuntimeOrigin.rec_1 origin extended computed types values

theorem TrackedOperand.weakenAcross {context : SemanticContext n} {extended : SemanticContext (n + 1)}
    {type value addedType : Value n} {added : Value (n + 1)}
    (origin : TrackedOperand context type value) (computed : ContextComputation context)
    (types : extended.types = context.types.weaken.extend addedType.weaken)
    (values : extended.values = context.values.weaken.extend added) :
    TrackedOperand extended type.weaken value.weaken := by
  refine ⟨StableOperand.weakenAcross origin.stable types values, origin.origin.weakenAcross computed types values, ?_, ?_⟩
  · rw [values]
    exact origin.typeReplay.extendScope added
  · rw [values]
    exact origin.valueReplay.extendScope added

theorem TrackedOperand.fresh {context : SemanticContext n} {type : Value n}
    (typeReplay : Value.Reevaluates context.values type type) :
    TrackedOperand (context.bind type) type.weaken type.freshNeutral := by
  have stable : StableOperand (context.bind type) type.weaken type.freshNeutral :=
    fun sub => ⟨_, _, sub.leftReevaluation.lookup 0, sub.rightReevaluation.lookup 0, sub.lookup 0⟩
  have typeFixed := typeReplay.extendScope type.freshNeutral
  have valueFixed : Value.Reevaluates (context.bind type).values type.freshNeutral type.freshNeutral :=
    .neutral (.var 0)
  exact ⟨stable, .neutral (.var (slot := 0) rfl) stable ⟨typeFixed, valueFixed⟩ .var, typeFixed, valueFixed⟩

/-- More generally than a source declaration, a type obtained by reading
    a value may be used for a fresh binder when it is interpreted and
    replays to itself. -/
theorem ContextComputation.bindStable {context : SemanticContext n} {type : Value n}
    (computed : ContextComputation context) (stable : StableType context type)
    (typeReplay : Value.Reevaluates context.values type type) : ContextComputation (context.bind type) := by
  obtain ⟨_, _, model⟩ := StableType.at_replay stable computed typeReplay
  exact computed.bindWithReplay typeReplay model

theorem TrackedOperand.openFunction {context : SemanticContext n} {A f : Value n}
    (tracked : TrackedOperand context (.pi A C) f) (computed : ContextComputation context)
    (opened : AppliesClosure C.weaken A.freshNeutral B) (applied : Applies f.weaken A.freshNeutral value) :
    TrackedOperand (context.bind A) B value := by
  have replay := tracked.typeReplay
  cases replay with
  | pi domainReplay _ =>
    have domain : StableType context A := StableType.piDomain (StableOperand.type tracked.stable)
    have inner := computed.bindStable domain domainReplay
    have function : TrackedOperand (context.bind A) (.pi A.weaken C.weaken) f.weaken :=
      tracked.weakenAcross computed rfl rfl
    exact function.application (TrackedOperand.fresh domainReplay) inner opened applied
      (fun {slots env body type run} _ => (Evaluates.termOrigins inner run).check)

end Tartlet.Proofs
