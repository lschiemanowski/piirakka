import Tartlet.Proofs.ReadBackOrigins

/-!
# Contexts with typing origins

Every slot provides the tracked declaration type and value that a
variable lookup needs. In a fresh extension the new slot is a
reflected variable. In a definition it is the tracked value of
the evaluated body.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

structure TrackedContext (context : SemanticContext n) : Prop where
  computed : ContextComputation context
  valueSupport : context.values.Supported context.Reflected
  typeSupport : context.types.Supported context.Reflected
  declaration : ∀ slot, TrackedType context (context.types.lookup slot)
  stored : ∀ slot, TrackedOperand context (context.types.lookup slot) (context.values.lookup slot)

/-- The original side of read-back only evaluates previously justified
    computations. It needs the model and exact declarations, while the
    side that rechecks syntax also needs tracked type origins. -/
structure ReplayContext (context : SemanticContext n) : Prop where
  computed : ContextComputation context
  types : Environment.Reevaluates context.values context.types context.types

theorem TrackedContext.empty : TrackedContext .empty :=
  ⟨ContextComputation.empty, trivial, trivial, fun slot => Fin.elim0 slot, fun slot => Fin.elim0 slot⟩

private theorem _root_.Tartlet.Semantics.Environment.Reevaluates.selfFromLookup
    {env : Environment n slots} {assignment : Environment n n}
    (replays : ∀ slot, Value.Reevaluates assignment (env.lookup slot) (env.lookup slot)) :
    Environment.Reevaluates assignment env env := by
  induction slots with
  | zero => cases env; exact .empty
  | succ slots ih =>
    cases env with
    | extend prior value => exact .extend (ih (fun slot => replays slot.succ)) (replays 0)

theorem TrackedContext.typesReplay {context : SemanticContext n} (tracked : TrackedContext context) :
    Environment.Reevaluates context.values context.types context.types :=
  Environment.Reevaluates.selfFromLookup (fun slot => (tracked.declaration slot).replay)

theorem TrackedContext.replayContext {context : SemanticContext n} (tracked : TrackedContext context) :
    ReplayContext context :=
  ⟨tracked.computed, tracked.typesReplay⟩

theorem ReplayContext.bind {context : SemanticContext n} {type : Value n}
    (replay : ReplayContext context) (stable : StableType context type)
    (fixed : Value.Reevaluates context.values type type) : ReplayContext (context.bind type) :=
  ⟨replay.computed.bindStable stable fixed,
    .extend (replay.types.extendScope type.freshNeutral) (fixed.extendScope type.freshNeutral)⟩

theorem TrackedContext.capture {context : SemanticContext n} (tracked : TrackedContext context) :
    StableCapture context context context.values :=
  StableCapture.identitySupported tracked.computed.leftReevaluation tracked.valueSupport tracked.typeSupport

theorem TrackedContext.origins {context : SemanticContext n} (tracked : TrackedContext context) :
    OriginEnvironment (RuntimeOrigin context) context context.values := by
  intro slot _ replay
  cases replay.deterministic (tracked.declaration slot).replay
  exact (tracked.stored slot).origin

theorem TrackedContext.bind {context : SemanticContext n} {A : Value n} (tracked : TrackedContext context)
    (domain : TrackedType context A) (support : A.Supported context.Reflected) :
    TrackedContext (context.bind A) := by
  have shift : ∀ slot, context.Reflected slot → (context.bind A).Reflected slot.succ :=
    fun _ => SemanticContext.Reflected.extendScope rfl
  have allowed := support.rename Fin.succ shift
  refine ⟨tracked.computed.bindStable domain.stable domain.replay,
    ⟨tracked.valueSupport.rename Fin.succ shift, allowed, ⟨_, rfl⟩⟩,
    ⟨tracked.typeSupport.rename Fin.succ shift, allowed⟩, ?_, ?_⟩
  · intro slot
    refine Fin.cases (domain.weakenAcross tracked.computed rfl rfl) (fun older => ?_) slot
    simpa only [SemanticContext.bind, Environment.lookup, Fin.cases_succ, Environment.weaken,
      Environment.lookup_rename, Value.weaken] using (tracked.declaration older).weakenAcross tracked.computed
        (extended := context.bind A) rfl rfl
  · intro slot
    refine Fin.cases (TrackedOperand.fresh domain.replay) (fun older => ?_) slot
    simpa only [SemanticContext.bind, Environment.lookup, Fin.cases_succ, Environment.weaken,
      Environment.lookup_rename, Value.weaken] using (tracked.stored older).weakenAcross tracked.computed
        (extended := context.bind A) rfl rfl

private theorem ContextComputation.defineTracked {context : SemanticContext n} {A value : Value n}
    (computed : ContextComputation context) (body : TrackedOperand context A value) :
    ContextComputation (context.define A value) := by
  obtain ⟨_, _, left, right, member⟩ := body.stable computed
  cases body.valueReplay.deterministic left
  cases body.valueReplay.deterministic right
  have shifted : Value.Reevaluates context.values.weaken value value.weaken :=
    Value.Reevaluates.renameTarget body.valueReplay Fin.succ
  exact (computed.rename Fin.succ).define (member.rename Fin.succ) shifted shifted

theorem TrackedContext.define {context : SemanticContext n} {A value : Value n} (tracked : TrackedContext context)
    (type : TrackedType context A) (body : TrackedOperand context A value)
    (typeSupported : A.Supported context.Reflected) (valueSupported : value.Supported context.Reflected) :
    TrackedContext (context.define A value) := by
  have shift : ∀ slot, context.Reflected slot → (context.define A value).Reflected slot.succ :=
    fun _ => SemanticContext.Reflected.extendScope rfl
  refine ⟨tracked.computed.defineTracked body,
    ⟨tracked.valueSupport.rename Fin.succ shift, valueSupported.rename Fin.succ shift⟩,
    ⟨tracked.typeSupport.rename Fin.succ shift, typeSupported.rename Fin.succ shift⟩, ?_, ?_⟩
  · intro slot
    refine Fin.cases (type.weakenAcross tracked.computed rfl rfl) (fun older => ?_) slot
    simpa only [SemanticContext.define, Environment.lookup, Fin.cases_succ, Environment.weaken,
      Environment.lookup_rename, Value.weaken] using (tracked.declaration older).weakenAcross tracked.computed
        (extended := context.define A value) rfl rfl
  · intro slot
    refine Fin.cases (body.weakenAcross tracked.computed rfl rfl) (fun older => ?_) slot
    simpa only [SemanticContext.define, Environment.lookup, Fin.cases_succ, Environment.weaken,
      Environment.lookup_rename, Value.weaken] using (tracked.stored older).weakenAcross tracked.computed
        (extended := context.define A value) rfl rfl

theorem TrackedContext.trackSynthesis {context : SemanticContext n} (tracked : TrackedContext context)
    (typing : Synthesizes context expression term A) (known : LocalComparisons (.synth typing))
    (run : Evaluates context.values term value) : TrackedOperand context A value :=
  (SynthesizedInCapture.synthesized tracked.capture tracked.computed.leftReevaluation tracked.origins
    typing known (typing.replaysType tracked.typesReplay tracked.computed.leftReevaluation) run).trackEvaluation tracked.computed

theorem TrackedContext.trackCheck {context : SemanticContext n} (tracked : TrackedContext context)
    (typing : Checks context expression A term) (known : LocalComparisons (.check typing))
    (type : TrackedType context A) (run : Evaluates context.values term value) : TrackedOperand context A value :=
  (CheckedInCapture.checked tracked.capture tracked.computed.leftReevaluation tracked.origins
    typing known type.stable type.replay run).trackEvaluation tracked.computed

theorem TrackedContext.trackFamily {context : SemanticContext n} (tracked : TrackedContext context)
    (typing : FormsFamily context expression A term F i) (known : LocalComparisons (.motive typing))
    (type : TrackedType context A) : TrackedOperand context (.pi A (.constant (.universe i))) F :=
  tracked.capture.trackMotive tracked.computed.leftReevaluation tracked.origins typing known type.stable type.replay
    typing.evaluates tracked.computed (Evaluates.termOrigins tracked.computed typing.evaluates).synthesize

end Tartlet.Proofs
