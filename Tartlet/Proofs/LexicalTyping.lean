import Tartlet.Proofs.LexicalReadBack
import Tartlet.Semantics.Typing

/-!
# Typing in corresponding lexical slots

The correspondence compares semantic declarations and values at each
renamed index. Typing uses the same elaborated syntax up to that index
change. Evaluation and read-back transport the premises of dependent
elimination and conversion.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

structure ReindexedContexts (source : SemanticContext n) (target : SemanticContext m)
    (ρ : Renaming n m) : Prop where
  types : ∀ slot, ReindexedValue m ((source.types.lookup slot).rename ρ) (target.types.lookup (ρ slot))
  values : ∀ slot, ReindexedValue m ((source.values.lookup slot).rename ρ) (target.values.lookup (ρ slot))

theorem ReindexedContexts.refl (context : SemanticContext n) : ReindexedContexts context context id := by
  constructor <;> intro slot <;> rw [Value.rename_id] <;> exact ReindexedValue.refl _

theorem ReindexedContexts.slots {source : SemanticContext n} {target : SemanticContext m}
    (related : ReindexedContexts source target ρ) :
    ReindexedSlots (source.values.rename ρ) target.values id ρ := by
  intro slot
  simpa only [Environment.lookup_rename, id_eq] using related.values slot

theorem ReindexedContexts.closure {source : SemanticContext n} {target : SemanticContext m}
    (related : ReindexedContexts source target ρ) (body : Term (n + 1)) :
    ReindexedClosure m (.syntax (source.values.rename ρ) body) (.syntax target.values (body.rename ρ.lift)) := by
  simpa only [Renaming.lift_id, Syntax.rename_id] using
    ReindexedClosure.lexical (body := body) id ρ related.slots

theorem ReindexedContexts.evaluate {source : SemanticContext n} {target : SemanticContext m} {term : Term n}
    (related : ReindexedContexts source target ρ) (evaluated : Evaluates source.values term value) :
    ∃ revised, Evaluates target.values (term.rename ρ) revised ∧ ReindexedValue m (value.rename ρ) revised :=
  (evaluated.rename ρ).reindexLexical related.slots (term.rename_id.symm)

theorem ReindexedContexts.bind {source : SemanticContext n} {target : SemanticContext m} {A : Value n}
    (related : ReindexedContexts source target ρ) (domain : ReindexedValue m (A.rename ρ) B) :
    ReindexedContexts (source.bind A) (target.bind B) ρ.lift where
  types := by
    intro slot
    refine Fin.cases ?_ (fun prior => ?_) slot
    · simpa only [SemanticContext.bind, Renaming.lift, Environment.lookup, Fin.cases_zero,
        Value.weaken, Value.rename_comp, Renaming.lift_succ] using domain.rename Fin.succ
    · simpa only [SemanticContext.bind, Renaming.lift, Environment.lookup, Fin.cases_succ, Environment.weaken,
        Environment.lookup_rename, Value.rename_comp, Renaming.lift_succ] using (related.types prior).rename Fin.succ
  values := by
    intro slot
    refine Fin.cases ?_ (fun prior => ?_) slot
    · simpa only [SemanticContext.bind, Renaming.lift, Environment.lookup, Fin.cases_zero, Value.freshNeutral_rename]
        using domain.fresh
    · simpa only [SemanticContext.bind, Renaming.lift, Environment.lookup, Fin.cases_succ, Environment.weaken,
        Environment.lookup_rename, Value.rename_comp, Renaming.lift_succ] using (related.values prior).rename Fin.succ

theorem ReindexedContexts.define {source : SemanticContext n} {target : SemanticContext m} {A a : Value n}
    (related : ReindexedContexts source target ρ) (types : ReindexedValue m (A.rename ρ) B)
    (values : ReindexedValue m (a.rename ρ) b) :
    ReindexedContexts (source.define A a) (target.define B b) ρ.lift where
  types := by
    intro slot
    refine Fin.cases ?_ (fun prior => ?_) slot
    · simpa only [SemanticContext.define, Renaming.lift, Environment.lookup, Fin.cases_zero,
        Value.weaken, Value.rename_comp, Renaming.lift_succ] using types.rename Fin.succ
    · simpa only [SemanticContext.define, Renaming.lift, Environment.lookup, Fin.cases_succ, Environment.weaken,
        Environment.lookup_rename, Value.rename_comp, Renaming.lift_succ] using (related.types prior).rename Fin.succ
  values := by
    intro slot
    refine Fin.cases ?_ (fun prior => ?_) slot
    · simpa only [SemanticContext.define, Renaming.lift, Environment.lookup, Fin.cases_zero,
        Value.weaken, Value.rename_comp, Renaming.lift_succ] using values.rename Fin.succ
    · simpa only [SemanticContext.define, Renaming.lift, Environment.lookup, Fin.cases_succ, Environment.weaken,
        Environment.lookup_rename, Value.rename_comp, Renaming.lift_succ] using (related.values prior).rename Fin.succ

theorem ReindexedContexts.beforeExtension {source : SemanticContext n} {extended : SemanticContext (n + 1)}
    {target : SemanticContext m} {ρ : Renaming (n + 1) m} {A value : Value (n + 1)}
    (contexts : ReindexedContexts extended target ρ)
    (types : extended.types = source.types.weaken.extend A)
    (values : extended.values = source.values.weaken.extend value) :
    ReindexedContexts source target (ρ ∘ Fin.succ) where
  types := fun slot => by
    simpa only [types, Function.comp_apply, Environment.lookup, Fin.cases_succ, Environment.weaken,
      Environment.lookup_rename, Value.rename_comp] using contexts.types slot.succ
  values := fun slot => by
    simpa only [values, Function.comp_apply, Environment.lookup, Fin.cases_succ, Environment.weaken,
      Environment.lookup_rename, Value.rename_comp] using contexts.values slot.succ

theorem ReindexedContexts.symm {source target : SemanticContext n} (contexts : ReindexedContexts source target id) :
    ReindexedContexts target source id where
  types := fun slot => by simpa only [Value.rename_id, id_eq] using (contexts.types slot).symm
  values := fun slot => by simpa only [Value.rename_id, id_eq] using (contexts.values slot).symm

mutual
  theorem _root_.Tartlet.Semantics.Synthesizes.reindexLexical {source : SemanticContext n}
      {target : SemanticContext m} {A : Value n} (typed : Synthesizes source expression term A)
      (contexts : ReindexedContexts source target ρ) :
      ∃ B, Synthesizes target (expression.rename ρ) (term.rename ρ) B ∧ ReindexedValue m (A.rename ρ) B :=
    match typed with
    | .var slot => ⟨_, .var (ρ slot), contexts.types slot⟩
    | .universe level => ⟨_, .universe level, .universe _⟩
    | .nat => ⟨_, .nat, .universe 0⟩
    | .atom => ⟨_, .atom, .universe 0⟩
    | .trivial => ⟨_, .trivial, .universe 0⟩
    | .absurd => ⟨_, .absurd, .universe 0⟩
    | .ann type body => by
      obtain ⟨_, formation, domains⟩ := type.reindexLexical contexts
      exact ⟨_, .ann formation (body.reindexLexical contexts domains), domains⟩
    | .pi domain body => by
      obtain ⟨_, first, domains⟩ := domain.reindexLexical contexts
      obtain ⟨_, last, _⟩ := body.reindexLexical (contexts.bind domains)
      exact ⟨_, .pi first last, .universe _⟩
    | .sigma domain body => by
      obtain ⟨_, first, domains⟩ := domain.reindexLexical contexts
      obtain ⟨_, last, _⟩ := body.reindexLexical (contexts.bind domains)
      exact ⟨_, .sigma first last, .universe _⟩
    | .app function argument original applied => by
      obtain ⟨_, fn, types⟩ := function.reindexLexical contexts
      cases types with
      | pi domains fibers =>
        obtain ⟨_, evaluated, values⟩ := contexts.evaluate original
        obtain ⟨_, opened, results⟩ := (applied.rename ρ).reindexLexical (.lam fibers) values
        exact ⟨_, .app fn (argument.reindexLexical contexts domains) evaluated opened, results⟩
    | .car pair => by
      obtain ⟨_, typed, types⟩ := pair.reindexLexical contexts
      cases types with
      | sigma domains _ => exact ⟨_, .car typed, domains⟩
    | .cdr pair original first applied => by
      obtain ⟨_, typed, types⟩ := pair.reindexLexical contexts
      cases types with
      | sigma _ fibers =>
        obtain ⟨_, evaluated, pairs⟩ := contexts.evaluate original
        obtain ⟨_, projected, components⟩ := (first.rename ρ).reindexLexical pairs
        obtain ⟨_, opened, results⟩ := (applied.rename ρ).reindexLexical (.lam fibers) components
        exact ⟨_, .cdr typed evaluated projected opened, results⟩
    | .eq type first last => by
      obtain ⟨_, formation, carriers⟩ := type.reindexLexical contexts
      exact ⟨_, .eq formation (first.reindexLexical contexts carriers) (last.reindexLexical contexts carriers),
        .universe _⟩
    | .indAbsurd proof code => by
      obtain ⟨_, formation, types⟩ := code.reindexLexical contexts
      exact ⟨_, .indAbsurd (proof.reindexLexical contexts .absurd) formation, types⟩
    | .indNat target motive atZero base step original atTarget => by
      obtain ⟨_, formed, families⟩ := motive.reindexLexical contexts .nat
      obtain ⟨_, evaluated, numbers⟩ := contexts.evaluate original
      obtain ⟨_, zero, baseTypes⟩ := (atZero.rename ρ).reindexLexical families .zero
      obtain ⟨_, applied, results⟩ := (atTarget.rename ρ).reindexLexical families numbers
      exact ⟨_, .indNat (target.reindexLexical contexts .nat) formed zero
        (base.reindexLexical contexts baseTypes) (step.reindexLexical contexts families.indNatStepType)
        evaluated applied, results⟩
    | .replace proof motive start base finish => by
      obtain ⟨_, typed, types⟩ := proof.reindexLexical contexts
      cases types with
      | eq carriers first last =>
        obtain ⟨_, formed, families⟩ := motive.reindexLexical contexts carriers
        obtain ⟨_, atStart, baseTypes⟩ := (start.rename ρ).reindexLexical families first
        obtain ⟨_, atFinish, results⟩ := (finish.rename ρ).reindexLexical families last
        exact ⟨_, .replace typed formed atStart (base.reindexLexical contexts baseTypes) atFinish, results⟩
  termination_by structural typed

  theorem _root_.Tartlet.Semantics.Checks.reindexLexical {source : SemanticContext n}
      {target : SemanticContext m} {A : Value n} {B : Value m} (typed : Checks source expression A term)
      (contexts : ReindexedContexts source target ρ) (expected : ReindexedValue m (A.rename ρ) B) :
      Checks target (expression.rename ρ) B (term.rename ρ) :=
    match typed with
    | .conv synthesized agreement => by
      obtain ⟨_, typed, inferred⟩ := synthesized.reindexLexical contexts
      exact .conv typed ((agreement.rename ρ).reindexLexical inferred expected)
    | .lam opened body => by
      cases expected with
      | pi domains fibers =>
        obtain ⟨_, revised, types⟩ :=
          (opened.rename_at_fresh ρ).reindexLexical (fibers.rename Fin.succ) domains.fresh
        exact .lam revised (body.reindexLexical (contexts.bind domains) types)
    | .cons first original opened last => by
      cases expected with
      | sigma domains fibers =>
        obtain ⟨_, evaluated, values⟩ := contexts.evaluate original
        obtain ⟨_, revised, types⟩ := (opened.rename ρ).reindexLexical (.lam fibers) values
        exact .cons (first.reindexLexical contexts domains) evaluated revised (last.reindexLexical contexts types)
    | .zero => by cases expected; exact .zero
    | .add1 predecessor => by cases expected; exact .add1 (predecessor.reindexLexical contexts .nat)
    | .sole => by cases expected; exact .sole
    | .quote symbol => by cases expected; exact .quote symbol
    | .same endpoints => by
      cases expected with
      | eq carriers first last =>
        obtain ⟨_, _, a, b, equal⟩ := endpoints
        exact .same ⟨_, _, (a.rename ρ).reindexLexical carriers first, (b.rename ρ).reindexLexical carriers last,
          equal.rename ρ⟩
  termination_by structural typed

  theorem _root_.Tartlet.Semantics.FormsType.reindexLexical {source : SemanticContext n}
      {target : SemanticContext m} {A : Value n} (formed : FormsType source expression term A level)
      (contexts : ReindexedContexts source target ρ) :
      ∃ B, FormsType target (expression.rename ρ) (term.rename ρ) B level ∧ ReindexedValue m (A.rename ρ) B :=
    match formed with
    | .type typed evaluated => by
      obtain ⟨_, synthesizes, sort⟩ := typed.reindexLexical contexts
      cases sort
      obtain ⟨_, run, values⟩ := contexts.evaluate evaluated
      exact ⟨_, .type synthesizes run, values⟩
  termination_by structural formed

  theorem _root_.Tartlet.Semantics.FormsFamily.reindexLexical {source : SemanticContext n}
      {target : SemanticContext m} {A F : Value n} {B : Value m}
      (formed : FormsFamily source expression A term F level)
      (contexts : ReindexedContexts source target ρ) (domain : ReindexedValue m (A.rename ρ) B) :
      ∃ G, FormsFamily target (expression.rename ρ) B (term.rename ρ) G level ∧ ReindexedValue m (F.rename ρ) G :=
    match formed with
    | .lam body => by
      obtain ⟨_, formed, _⟩ := body.reindexLexical (contexts.bind domain)
      exact ⟨_, .lam formed, .lam (contexts.closure _)⟩
    | .synth typed agrees opened evaluated => by
      obtain ⟨_, synthesizes, function⟩ := typed.reindexLexical contexts
      cases function with
      | pi domains fibers =>
        obtain ⟨_, revised, sort⟩ :=
          (opened.rename_at_fresh ρ).reindexLexical (fibers.rename Fin.succ) domain.fresh
        cases sort
        obtain ⟨_, run, values⟩ := contexts.evaluate evaluated
        exact ⟨_, .synth synthesizes ((agrees.rename ρ).reindexLexical domains domain) revised run, values⟩
  termination_by structural formed
end

end Tartlet.Proofs
