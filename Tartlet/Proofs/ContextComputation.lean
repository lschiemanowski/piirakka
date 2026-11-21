import Tartlet.Proofs.Fundamental
import Tartlet.Proofs.Correctness

/-!
# Computation in the original context

A context can serve as its own related substitution when its stored
values replay exactly. A separate replay of its types ensures that
the read-back obtained from the logical relation uses the original
synthesized type.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics Tartlet.Implementation

/-- The identity instance of the model for a semantic context. -/
abbrev ContextComputation (context : SemanticContext n) : Prop :=
  RelatedSubstitution .standard context context.values context.values context.values context.values

theorem ContextComputation.empty : ContextComputation .empty :=
  RelatedSubstitution.empty

private theorem _root_.Tartlet.Semantics.FormsFamily.replaysValue {context : SemanticContext n}
    (formed : FormsFamily context expression domain term motive level)
    (replay : context.values.Reevaluates context.values context.values) :
    motive.Reevaluates context.values motive := by
  cases formed with
  | lam _ => exact .lam (.syntax replay)
  | synth _ _ _ evaluated => exact evaluated.reevaluates evaluated replay

/-- The synthesized type replays exactly if context lookup and evaluation
    do. This uses only the type-computing premises of synthesis. -/
theorem _root_.Tartlet.Semantics.Synthesizes.replaysType {context : SemanticContext n}
    (typed : Synthesizes context expression term type)
    (types : Environment.Reevaluates context.values context.types context.types)
    (values : context.values.Reevaluates context.values context.values) :
    type.Reevaluates context.values type :=
  match typed with
  | .var slot => types.lookup slot
  | .universe _ | .nat | .atom | .trivial | .absurd | .pi .. | .sigma .. | .eq .. => .universe
  | .ann formed _ | .indAbsurd _ formed => by
    cases formed with
    | type _ evaluated => exact evaluated.reevaluates evaluated values
  | .app function _ evaluated applied => by
    have functionType := function.replaysType types values
    cases functionType with
    | pi _ closure =>
      exact applied.reevaluates applied (.lam closure) (evaluated.reevaluates evaluated values)
  | .car pair => by
    have pairType := pair.replaysType types values
    cases pairType with | sigma domain _ => exact domain
  | .cdr pair evaluated projected applied => by
    have pairType := pair.replaysType types values
    cases pairType with
    | sigma _ closure =>
      exact applied.reevaluates applied (.lam closure)
        (projected.reevaluates projected (evaluated.reevaluates evaluated values))
  | .indNat _ motive _ _ _ evaluated applied =>
    applied.reevaluates applied (motive.replaysValue values) (evaluated.reevaluates evaluated values)
  | .replace proof motive _ _ applied => by
    have proofType := proof.replaysType types values
    cases proofType with
    | eq _ _ endpoint => exact applied.reevaluates applied (motive.replaysValue values) endpoint
termination_by structural typed

private theorem lookup_weakenExtend {s : Environment n n}
    (value : Value (n + 1)) (slot : Fin n) :
    (s.weaken.extend value).lookup slot.succ = (s.lookup slot).weaken := by
  simp only [Environment.lookup, Fin.cases_succ, Environment.weaken, Environment.lookup_rename, Value.weaken]

theorem _root_.Tartlet.Semantics.Environment.Reevaluates.extendScope {s : Environment n n}
    (replay : Environment.Reevaluates s env env') (value : Value (n + 1)) :
    Environment.Reevaluates (s.weaken.extend value) env.weaken env'.weaken :=
  replay.reindex Fin.succ Fin.succ (lookup_weakenExtend value)

theorem _root_.Tartlet.Semantics.Value.Reevaluates.extendScope {s : Environment n n}
    (replay : Value.Reevaluates s source value) (added : Value (n + 1)) :
    Value.Reevaluates (s.weaken.extend added) source.weaken value.weaken :=
  replay.reindex Fin.succ Fin.succ (lookup_weakenExtend added)

private theorem _root_.Tartlet.Semantics.Environment.Reevaluates.weakenedPrefix
    {s : Environment k k} {env : Environment n slots} {value : Value (n + 1)}
    {ρ : Renaming (n + 1) k}
    (replay : Environment.Reevaluates s ((env.weaken.extend value).rename ρ)
      ((env.weaken.extend value).rename ρ)) :
    Environment.Reevaluates s (env.rename (ρ ∘ Fin.succ)) (env.rename (ρ ∘ Fin.succ)) := by
  cases replay with
  | extend earlier _ => simpa only [Environment.weaken, Environment.rename_comp] using earlier

private theorem _root_.Tartlet.Semantics.Evaluates.replaysAt {env : Environment n slots}
    {s : Environment k k} (run : Evaluates env term value) (ρ : Renaming n k)
    (replay : Environment.Reevaluates s (env.rename ρ) (env.rename ρ)) :
    Value.Reevaluates s (value.rename ρ) (value.rename ρ) :=
  (run.rename ρ).reevaluates (run.rename ρ) replay

mutual
  /-- Validity supplies an evaluation origin for an exact semantic type,
      including when that origin is in a captured environment. -/
  theorem _root_.Tartlet.Semantics.ValidType.replaysAt {context : SemanticContext n}
      {s : Environment k k} (valid : ValidType context type) (ρ : Renaming n k)
      (replay : Environment.Reevaluates s (context.values.rename ρ) (context.values.rename ρ)) :
      Value.Reevaluates s (type.rename ρ) (type.rename ρ) :=
    match n, context, type, valid with
    | _, _, _, .formed (.type _ evaluated) => evaluated.replaysAt ρ replay
    | _, _, _, .instantiated _ captured _ evaluated =>
      evaluated.replaysAt ρ (captured.replaysAt ρ replay)
    | _, _, _, .weakenBind _ prior => by
      simpa only [Value.weaken, Value.rename_comp] using prior.replaysAt _ replay.weakenedPrefix
    | _, _, _, .weakenDefine _ _ prior => by
      simpa only [Value.weaken, Value.rename_comp] using prior.replaysAt _ replay.weakenedPrefix
  termination_by structural valid

  theorem _root_.Tartlet.Semantics.Denotes.replaysAt {context : SemanticContext n}
      {s : Environment k k} (denotes : Denotes context type value) (ρ : Renaming n k)
      (replay : Environment.Reevaluates s (context.values.rename ρ) (context.values.rename ρ)) :
      Value.Reevaluates s (value.rename ρ) (value.rename ρ) :=
    match n, context, type, value, denotes with
    | _, _, _, _, .checked _ evaluated | _, _, _, _, .synthesized _ evaluated => evaluated.replaysAt ρ replay
    | _, _, _, _, .instantiated _ captured _ _ _ evaluated =>
      evaluated.replaysAt ρ (captured.replaysAt ρ replay)
    | _, _, _, _, .weakenBind _ prior => by
      simpa only [Value.weaken, Value.rename_comp] using prior.replaysAt _ replay.weakenedPrefix
    | _, _, _, _, .weakenDefine _ _ prior => by
      simpa only [Value.weaken, Value.rename_comp] using prior.replaysAt _ replay.weakenedPrefix
  termination_by structural denotes

  theorem _root_.Tartlet.Semantics.Instantiates.replaysAt {context : SemanticContext n}
      {s : Environment k k} (captured : Instantiates context telescope env) (ρ : Renaming n k)
      (replay : Environment.Reevaluates s (context.values.rename ρ) (context.values.rename ρ)) :
      Environment.Reevaluates s (env.rename ρ) (env.rename ρ) :=
    match captured with
    | .empty => .empty
    | .bind prior _ argument => .extend (prior.replaysAt ρ replay) (argument.replaysAt ρ replay)
    | .define prior evaluated =>
      let earlier := prior.replaysAt ρ replay
      .extend earlier (evaluated.replaysAt ρ earlier)
  termination_by structural captured
end

theorem _root_.Tartlet.Semantics.ValidType.replaysType {context : SemanticContext n}
    (valid : ValidType context type)
    (replay : Environment.Reevaluates context.values context.values context.values) :
    Value.Reevaluates context.values type type := by
  simpa only [Value.rename_id] using valid.replaysAt id
    (by simpa only [Environment.rename_id] using replay)

theorem _root_.Tartlet.Semantics.Denotes.replaysValue {context : SemanticContext n}
    (denotes : Denotes context type value)
    (replay : Environment.Reevaluates context.values context.values context.values) :
    Value.Reevaluates context.values value value := by
  simpa only [Value.rename_id] using denotes.replaysAt id
    (by simpa only [Environment.rename_id] using replay)

theorem _root_.Tartlet.Semantics.SemanticContext.WellFormed.replays {context : SemanticContext n}
    (wf : context.WellFormed) :
    Environment.Reevaluates context.values context.values context.values ∧
    Environment.Reevaluates context.values context.types context.types := by
  induction wf with
  | empty => exact ⟨.empty, .empty⟩
  | bind _ valid ih =>
    refine ⟨.extend (ih.1.extendScope _) (.neutral (.var 0)), .extend (ih.2.extendScope _) ?_⟩
    exact (valid.replaysType ih.1).reindex Fin.succ Fin.succ (lookup_weakenExtend _)
  | defineChecked _ formation _ evaluated ih =>
    have valueReplay := evaluated.reevaluates evaluated ih.1
    have typeReplay := (ValidType.formed formation).replaysType ih.1
    exact ⟨.extend (ih.1.extendScope _) (valueReplay.reindex Fin.succ Fin.succ (lookup_weakenExtend _)),
      .extend (ih.2.extendScope _) (typeReplay.reindex Fin.succ Fin.succ (lookup_weakenExtend _))⟩
  | define _ typed evaluated ih =>
    have valueReplay := evaluated.reevaluates evaluated ih.1
    have typeReplay := typed.replaysType ih.2 ih.1
    exact ⟨.extend (ih.1.extendScope _) (valueReplay.reindex Fin.succ Fin.succ (lookup_weakenExtend _)),
      .extend (ih.2.extendScope _) (typeReplay.reindex Fin.succ Fin.succ (lookup_weakenExtend _))⟩

/-- A binding adds an interpreted fresh neutral at the exact stored type. -/
theorem ContextComputation.bindWithReplay {context : SemanticContext n} {type : Value n}
    {relation : RelatedCandidate type type}
    (computation : ContextComputation context)
    (typeReplay : Value.Reevaluates context.values type type)
    (model : InterpretedAt .standard level relation) :
    ContextComputation (context.bind type) := by
  have renamed := RelatedSubstitution.rename computation Fin.succ
  have shifted := typeReplay.reindex id Fin.succ (σ' := context.values.weaken)
    (Environment.lookup_rename context.values Fin.succ)
  simp only [Value.rename_id] at shifted
  have fresh : relation.holds Fin.succ type.freshNeutral type.freshNeutral := by
    simpa only [Value.rename_id, Function.comp_id] using relation.fresh (id : Renaming n n)
  have argument : RelatedValueAt .standard context.values.weaken context.values.weaken type
      type.freshNeutral type.freshNeutral :=
    ⟨_, _, relation.reindex Fin.succ, _, shifted, shifted, model.reindex Fin.succ, fresh⟩
  exact renamed.bind argument

theorem ContextComputation.bind {context : SemanticContext n} {type : Value n}
    {relation : RelatedCandidate type type}
    (computation : ContextComputation context) (valid : ValidType context type)
    (model : InterpretedAt .standard level relation) :
    ContextComputation (context.bind type) :=
  computation.bindWithReplay (valid.replaysType computation.leftReevaluation) model

theorem ContextComputation.defineEvaluated {context : SemanticContext n}
    (computation : ContextComputation context)
    (evaluated : Evaluates context.values term value)
    (related : RelatedEvaluation .standard context.values context.values context.values context.values term type) :
    ContextComputation (context.define type value) := by
  have replay := evaluated.reevaluates evaluated computation.leftReevaluation
  obtain ⟨_, _, left, right, body⟩ := related
  cases left.deterministic evaluated
  cases right.deterministic evaluated
  have renamed := RelatedSubstitution.rename computation Fin.succ
  have revised := replay.reindex id Fin.succ (σ' := context.values.weaken)
    (Environment.lookup_rename context.values Fin.succ)
  simp only [Value.rename_id] at revised
  exact renamed.define (body.rename Fin.succ) revised revised

/-- A successful definition preserves the model of its preceding context
    once its typing derivation has substitution-stable comparisons. -/
theorem ContextComputation.define {context : SemanticContext n}
    (computation : ContextComputation context)
    (typed : Synthesizes context expression term type)
    (evaluated : Evaluates context.values term value)
    (comparisons : LocalComparisons (.synth typed)) :
    ContextComputation (context.define type value) :=
  computation.defineEvaluated evaluated (typed.relatedEvaluation comparisons computation)

/-- The logical relation gives normalization at the precise type in the
    original judgment once the context and local comparisons are modeled. -/
theorem ContextComputation.normalizesAtReplay {context : SemanticContext n}
    (computation : ContextComputation context)
    (replay : Value.Reevaluates context.values type type)
    (typed : Synthesizes context expression term type)
    (comparisons : LocalComparisons (.synth typed)) :
    ∃ output, (normalize context expression).Returns output := by
  obtain ⟨_, _, evaluated, _, _, _, relation, _, left, _, _, member⟩ :=
    typed.relatedEvaluation comparisons computation
  cases replay.deterministic left
  obtain ⟨_, _, typeRead, _, _⟩ := relation.typesAgree
  obtain ⟨_, _, valueRead, _, _⟩ := relation.reifyAtIdentity member
  exact ⟨_, normalize_complete (.annotated typed evaluated typeRead valueRead)⟩

theorem ContextComputation.normalizes {context : SemanticContext n}
    (computation : ContextComputation context) (wellFormed : context.WellFormed)
    (typed : Synthesizes context expression term type)
    (comparisons : LocalComparisons (.synth typed)) :
    ∃ output, (normalize context expression).Returns output :=
  computation.normalizesAtReplay (typed.replaysType wellFormed.replays.2 computation.leftReevaluation) typed comparisons

end Tartlet.Proofs
