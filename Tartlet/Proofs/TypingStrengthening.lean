import Tartlet.Proofs.Conversion
import Tartlet.Proofs.LexicalTyping
import Tartlet.Proofs.ReadBackStrengthening

/-!
# Reflecting typing along a context embedding

A judgment in the larger context can be recovered in the smaller
context when its expression uses the embedded slots and the
corresponding declarations agree in their lexical layouts.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

theorem ReindexedContexts.evaluateBeforeRename {source : SemanticContext n} {target : SemanticContext m}
    {term : Term n} (contexts : ReindexedContexts source target ρ)
    (run : Evaluates target.values (term.rename ρ) value) :
    ∃ original, Evaluates source.values term original ∧ ReindexedValue m (original.rename ρ) value := by
  have slots : ReindexedSlots target.values (source.values.rename ρ) ρ id :=
    fun slot => (contexts.slots slot).symm
  obtain ⟨_, lowered, values⟩ := run.reindexLexical slots rfl
  rw [Syntax.rename_id] at lowered
  obtain ⟨_, evaluated, rfl⟩ := lowered.beforeRename ρ source.values rfl
  exact ⟨_, evaluated, values.symm⟩

private theorem _root_.Tartlet.Semantics.Applies.beforeLexical {f a : Value n} {ρ : Renaming n m}
    (run : Applies function argument value) (functions : ReindexedValue m (f.rename ρ) function)
    (arguments : ReindexedValue m (a.rename ρ) argument) :
    ∃ original, Applies f a original ∧ ReindexedValue m (original.rename ρ) value := by
  obtain ⟨_, run, layouts⟩ := run.reindexLexical functions.symm arguments.symm
  obtain ⟨_, lowered, rfl⟩ := run.beforeRename ρ f a rfl rfl
  exact ⟨_, lowered, layouts.symm⟩

private theorem _root_.Tartlet.Semantics.AppliesClosure.beforeLexical {C : Closure n} {a : Value n} {ρ : Renaming n m}
    (run : AppliesClosure D argument value) (families : ReindexedClosure m (C.rename ρ) D)
    (arguments : ReindexedValue m (a.rename ρ) argument) :
    ∃ original, AppliesClosure C a original ∧ ReindexedValue m (original.rename ρ) value :=
  Applies.beforeLexical (f := .lam C) run (.lam families) arguments

private theorem _root_.Tartlet.Semantics.AppliesClosure.beforeLexicalAtFresh
    {A : Value n} {C : Closure n} {ρ : Renaming n m}
    (run : AppliesClosure D.weaken B.freshNeutral value)
    (domains : ReindexedValue m (A.rename ρ) B) (families : ReindexedClosure m (C.rename ρ) D) :
    ∃ original, AppliesClosure C.weaken A.freshNeutral original ∧
      ReindexedValue (m + 1) (original.rename ρ.lift) value := by
  have closure := families.rename Fin.succ
  rw [← Closure.weaken, ← Closure.weaken_rename] at closure
  have fresh := domains.fresh
  rw [← Value.freshNeutral_rename] at fresh
  exact AppliesClosure.beforeLexical run closure fresh

private theorem _root_.Tartlet.Semantics.ProjectsFirst.beforeLexical {pair : Value n} {ρ : Renaming n m}
    (projected : ProjectsFirst p a) (pairs : ReindexedValue m (pair.rename ρ) p) :
    ∃ original, ProjectsFirst pair original ∧ ReindexedValue m (original.rename ρ) a := by
  obtain ⟨_, reindexed, layouts⟩ := projected.reindexLexical pairs.symm
  obtain ⟨_, originalProjection, rfl⟩ := ProjectsFirst.beforeRename (pair := pair) ρ reindexed
  exact ⟨_, originalProjection, layouts.symm⟩

theorem _root_.Tartlet.Semantics.Conversion.TypesAgree.beforeLexical {A B : Value n} {ρ : Renaming n m}
    (agreement : Conversion.TypesAgree D E) (injective : Function.Injective ρ)
    (first : ReindexedValue m (A.rename ρ) D) (second : ReindexedValue m (B.rename ρ) E) :
    Conversion.TypesAgree A B := by
  obtain ⟨_, _, left, right, equal⟩ := agreement.reindexLexical first.symm second.symm
  obtain ⟨_, leftOriginal, rfl⟩ := ReadsType.beforeRename (type := A) ρ left
  obtain ⟨_, rightOriginal, rfl⟩ := ReadsType.beforeRename (type := B) ρ right
  exact ⟨_, _, leftOriginal, rightOriginal, equal.beforeRename injective⟩

theorem _root_.Tartlet.Semantics.Conversion.ValuesAgree.beforeLexical {A a b : Value n} {ρ : Renaming n m}
    (agreement : Conversion.ValuesAgree D x y) (injective : Function.Injective ρ)
    (carrier : ReindexedValue m (A.rename ρ) D) (first : ReindexedValue m (a.rename ρ) x)
    (second : ReindexedValue m (b.rename ρ) y) : Conversion.ValuesAgree A a b := by
  obtain ⟨_, _, left, right, equal⟩ := agreement.reindexLexical carrier.symm first.symm second.symm
  obtain ⟨_, leftOriginal, rfl⟩ := ReadsTerm.beforeRename (type := A) (value := a) ρ left
  obtain ⟨_, rightOriginal, rfl⟩ := ReadsTerm.beforeRename (type := A) (value := b) ρ right
  exact ⟨_, _, leftOriginal, rightOriginal, equal.beforeRename injective⟩

private theorem ReindexedValue.piBeforeRename {A : Value n} {ρ : Renaming n m}
    (layout : ReindexedValue m (A.rename ρ) (.pi D E)) :
    ∃ B C, A = .pi B C ∧ ReindexedValue m (B.rename ρ) D ∧ ReindexedClosure m (C.rename ρ) E := by
  cases A <;> simp only [Value.rename] at layout <;> cases layout
  exact ⟨_, _, rfl, by assumption, by assumption⟩

private theorem ReindexedValue.sigmaBeforeRename {A : Value n} {ρ : Renaming n m}
    (layout : ReindexedValue m (A.rename ρ) (.sigma D E)) :
    ∃ B C, A = .sigma B C ∧ ReindexedValue m (B.rename ρ) D ∧ ReindexedClosure m (C.rename ρ) E := by
  cases A <;> simp only [Value.rename] at layout <;> cases layout
  exact ⟨_, _, rfl, by assumption, by assumption⟩

private theorem ReindexedValue.eqBeforeRename {A : Value n} {ρ : Renaming n m}
    (layout : ReindexedValue m (A.rename ρ) (.eq D x y)) :
    ∃ B a b, A = .eq B a b ∧ ReindexedValue m (B.rename ρ) D ∧
      ReindexedValue m (a.rename ρ) x ∧ ReindexedValue m (b.rename ρ) y := by
  cases A <;> simp only [Value.rename] at layout <;> cases layout
  exact ⟨_, _, _, rfl, by assumption, by assumption, by assumption⟩

private theorem ReindexedValue.universeBeforeRename {A : Value n} {ρ : Renaming n m}
    (layout : ReindexedValue m (A.rename ρ) (.universe level)) : A = .universe level := by
  cases A <;> simp only [Value.rename] at layout <;> cases layout
  rfl

mutual
  theorem _root_.Tartlet.Semantics.Synthesizes.beforeRename {source : SemanticContext n}
      {target : SemanticContext m} {ρ : Renaming n m}
      (typed : Synthesizes target expression term type) (contexts : ReindexedContexts source target ρ)
      (injective : Function.Injective ρ) (original : Expr n) (same : original.rename ρ = expression) :
      ∃ elaborated A, Synthesizes source original elaborated A ∧ elaborated.rename ρ = term ∧
        ReindexedValue m (A.rename ρ) type :=
    match typed with
    | .var slot => by
      cases original <;> simp [Syntax.rename] at same
      cases same
      exact ⟨_, _, .var _, rfl, contexts.types _⟩
    | .universe level => by
      cases original <;> simp [Syntax.rename] at same
      cases same
      exact ⟨_, _, .universe level, rfl, .universe _⟩
    | .nat => by cases original <;> simp [Syntax.rename] at same; exact ⟨_, _, .nat, rfl, .universe _⟩
    | .atom => by cases original <;> simp [Syntax.rename] at same; exact ⟨_, _, .atom, rfl, .universe _⟩
    | .trivial => by cases original <;> simp [Syntax.rename] at same; exact ⟨_, _, .trivial, rfl, .universe _⟩
    | .absurd => by cases original <;> simp [Syntax.rename] at same; exact ⟨_, _, .absurd, rfl, .universe _⟩
    | .ann annotation body => by
      cases original <;> simp [Syntax.rename] at same
      obtain ⟨_, _, formed, rfl, types⟩ := annotation.beforeRename contexts injective _ same.1
      obtain ⟨_, checked, rfl⟩ := body.beforeRename contexts injective types _ same.2
      exact ⟨_, _, .ann formed checked, rfl, types⟩
    | .pi domain body => by
      cases original <;> simp [Syntax.rename] at same
      obtain ⟨_, _, formed, rfl, domains⟩ := domain.beforeRename contexts injective _ same.1
      obtain ⟨_, _, codomain, rfl, _⟩ :=
        body.beforeRename (contexts.bind domains) (Renaming.lift_injective injective) _ same.2
      exact ⟨_, _, .pi formed codomain, rfl, .universe _⟩
    | .sigma domain body => by
      cases original <;> simp [Syntax.rename] at same
      obtain ⟨_, _, formed, rfl, domains⟩ := domain.beforeRename contexts injective _ same.1
      obtain ⟨_, _, codomain, rfl, _⟩ :=
        body.beforeRename (contexts.bind domains) (Renaming.lift_injective injective) _ same.2
      exact ⟨_, _, .sigma formed codomain, rfl, .universe _⟩
    | .app function argument evaluated applied => by
      cases original <;> simp [Syntax.rename] at same
      obtain ⟨_, _, fn, rfl, functionType⟩ := function.beforeRename contexts injective _ same.1
      obtain ⟨_, _, rfl, domains, families⟩ := functionType.piBeforeRename
      obtain ⟨_, checked, rfl⟩ := argument.beforeRename contexts injective domains _ same.2
      obtain ⟨_, run, values⟩ := contexts.evaluateBeforeRename evaluated
      obtain ⟨_, opened, results⟩ := applied.beforeLexical families values
      exact ⟨_, _, .app fn checked run opened, rfl, results⟩
    | .car pair => by
      cases original <;> simp [Syntax.rename] at same
      obtain ⟨_, _, typed, rfl, pairType⟩ := pair.beforeRename contexts injective _ same
      obtain ⟨_, _, rfl, domains, _⟩ := pairType.sigmaBeforeRename
      exact ⟨_, _, .car typed, rfl, domains⟩
    | .cdr pair evaluated first applied => by
      cases original <;> simp [Syntax.rename] at same
      obtain ⟨_, _, typed, rfl, pairType⟩ := pair.beforeRename contexts injective _ same
      obtain ⟨_, _, rfl, _, families⟩ := pairType.sigmaBeforeRename
      obtain ⟨_, run, values⟩ := contexts.evaluateBeforeRename evaluated
      obtain ⟨_, first, firsts⟩ := first.beforeLexical values
      obtain ⟨_, opened, results⟩ := applied.beforeLexical families firsts
      exact ⟨_, _, .cdr typed run first opened, rfl, results⟩
    | .eq carrier first last => by
      cases original <;> simp [Syntax.rename] at same
      obtain ⟨_, _, formed, rfl, types⟩ := carrier.beforeRename contexts injective _ same.1
      obtain ⟨_, lhs, rfl⟩ := first.beforeRename contexts injective types _ same.2.1
      obtain ⟨_, rhs, rfl⟩ := last.beforeRename contexts injective types _ same.2.2
      exact ⟨_, _, .eq formed lhs rhs, rfl, .universe _⟩
    | .indAbsurd proof code => by
      cases original <;> simp [Syntax.rename] at same
      obtain ⟨_, checked, rfl⟩ := proof.beforeRename (A := .absurd) contexts injective .absurd _ same.1
      obtain ⟨_, _, formed, rfl, types⟩ := code.beforeRename contexts injective _ same.2
      exact ⟨_, _, .indAbsurd checked formed, rfl, types⟩
    | .indNat target motive atZero base step evaluated atTarget => by
      cases original <;> simp [Syntax.rename] at same
      obtain ⟨_, checked, rfl⟩ := target.beforeRename (A := .nat) contexts injective .nat _ same.1
      obtain ⟨_, originalMotive, formed, rfl, families⟩ :=
        motive.beforeRename (A := .nat) contexts injective .nat _ same.2.1
      obtain ⟨_, originalZero, types⟩ := atZero.beforeLexical (a := .zero) families .zero
      obtain ⟨_, originalBase, rfl⟩ := base.beforeRename contexts injective types _ same.2.2.1
      obtain ⟨_, originalStep, rfl⟩ := step.beforeRename (A := indNatStepType originalMotive)
        contexts injective families.indNatStepType _ same.2.2.2
      obtain ⟨_, run, values⟩ := contexts.evaluateBeforeRename evaluated
      obtain ⟨_, originalTarget, results⟩ := atTarget.beforeLexical families values
      exact ⟨_, _, .indNat checked formed originalZero originalBase originalStep run originalTarget, rfl, results⟩
    | .replace proof motive atFirst base atLast => by
      cases original <;> simp [Syntax.rename] at same
      obtain ⟨_, _, typed, rfl, eqType⟩ := proof.beforeRename contexts injective _ same.1
      obtain ⟨_, _, _, rfl, carriers, firsts, lasts⟩ := eqType.eqBeforeRename
      obtain ⟨_, _, formed, rfl, families⟩ := motive.beforeRename contexts injective carriers _ same.2.1
      obtain ⟨_, first, types⟩ := atFirst.beforeLexical families firsts
      obtain ⟨_, checked, rfl⟩ := base.beforeRename contexts injective types _ same.2.2
      obtain ⟨_, last, results⟩ := atLast.beforeLexical families lasts
      exact ⟨_, _, .replace typed formed first checked last, rfl, results⟩
  termination_by structural typed

  theorem _root_.Tartlet.Semantics.Checks.beforeRename {source : SemanticContext n}
      {target : SemanticContext m} {A : Value n} {ρ : Renaming n m}
      (typed : Checks target expression type term) (contexts : ReindexedContexts source target ρ)
      (injective : Function.Injective ρ) (expected : ReindexedValue m (A.rename ρ) type)
      (original : Expr n) (same : original.rename ρ = expression) :
      ∃ elaborated, Checks source original A elaborated ∧ elaborated.rename ρ = term :=
    match typed with
    | .conv synthesis agreement => by
      obtain ⟨_, _, inferred, rfl, types⟩ := synthesis.beforeRename contexts injective original same
      exact ⟨_, .conv inferred (agreement.beforeLexical injective types expected), rfl⟩
    | .lam opened body => by
      cases original <;> simp [Syntax.rename] at same
      obtain ⟨_, _, rfl, domains, families⟩ := expected.piBeforeRename
      obtain ⟨_, originalOpening, types⟩ := opened.beforeLexicalAtFresh domains families
      obtain ⟨_, checked, rfl⟩ :=
        body.beforeRename (contexts.bind domains) (Renaming.lift_injective injective) types _ same
      exact ⟨_, .lam originalOpening checked, rfl⟩
    | .cons first evaluated opened last => by
      cases original <;> simp [Syntax.rename] at same
      obtain ⟨_, _, rfl, domains, families⟩ := expected.sigmaBeforeRename
      obtain ⟨_, head, rfl⟩ := first.beforeRename contexts injective domains _ same.1
      obtain ⟨_, run, values⟩ := contexts.evaluateBeforeRename evaluated
      obtain ⟨_, opened, types⟩ := opened.beforeLexical families values
      obtain ⟨_, tail, rfl⟩ := last.beforeRename contexts injective types _ same.2
      exact ⟨_, .cons head run opened tail, rfl⟩
    | .zero => by
      cases original <;> simp [Syntax.rename] at same
      cases A <;> simp only [Value.rename] at expected <;> cases expected
      exact ⟨_, .zero, rfl⟩
    | .add1 pred => by
      cases original <;> simp [Syntax.rename] at same
      cases A <;> simp only [Value.rename] at expected <;> cases expected
      obtain ⟨_, checked, rfl⟩ := pred.beforeRename (A := .nat) contexts injective .nat _ same
      exact ⟨_, .add1 checked, rfl⟩
    | .sole => by
      cases original <;> simp [Syntax.rename] at same
      cases A <;> simp only [Value.rename] at expected <;> cases expected
      exact ⟨_, .sole, rfl⟩
    | .quote symbol => by
      cases original <;> simp [Syntax.rename] at same
      cases A <;> simp only [Value.rename] at expected <;> cases expected
      cases same
      exact ⟨_, .quote symbol, rfl⟩
    | .same agree => by
      cases original <;> simp [Syntax.rename] at same
      obtain ⟨_, _, _, rfl, carriers, firsts, lasts⟩ := expected.eqBeforeRename
      exact ⟨_, .same (agree.beforeLexical injective carriers firsts lasts), rfl⟩
  termination_by structural typed

  theorem _root_.Tartlet.Semantics.FormsType.beforeRename {source : SemanticContext n}
      {target : SemanticContext m} {ρ : Renaming n m}
      (typed : FormsType target expression term type level) (contexts : ReindexedContexts source target ρ)
      (injective : Function.Injective ρ) (original : Expr n) (same : original.rename ρ = expression) :
      ∃ elaborated A, FormsType source original elaborated A level ∧ elaborated.rename ρ = term ∧
        ReindexedValue m (A.rename ρ) type :=
    match typed with
    | .type typing evaluated => by
      obtain ⟨_, _, synthesis, rfl, types⟩ := typing.beforeRename contexts injective original same
      cases types.universeBeforeRename
      obtain ⟨_, run, layouts⟩ := contexts.evaluateBeforeRename evaluated
      exact ⟨_, _, .type synthesis run, rfl, layouts⟩
  termination_by structural typed

  theorem _root_.Tartlet.Semantics.FormsFamily.beforeRename {source : SemanticContext n}
      {target : SemanticContext m} {A : Value n} {ρ : Renaming n m}
      (typed : FormsFamily target expression domain term value level) (contexts : ReindexedContexts source target ρ)
      (injective : Function.Injective ρ) (domains : ReindexedValue m (A.rename ρ) domain)
      (original : Expr n) (same : original.rename ρ = expression) :
      ∃ elaborated F, FormsFamily source original A elaborated F level ∧ elaborated.rename ρ = term ∧
        ReindexedValue m (F.rename ρ) value :=
    match typed with
    | .lam body => by
      cases original <;> simp [Syntax.rename] at same
      obtain ⟨_, _, formed, rfl, _⟩ :=
        body.beforeRename (contexts.bind domains) (Renaming.lift_injective injective) _ same
      exact ⟨_, _, .lam formed, rfl, .lam (contexts.closure _)⟩
    | .synth typed agreement opened evaluated => by
      obtain ⟨_, _, synthesized, rfl, types⟩ := typed.beforeRename contexts injective original same
      obtain ⟨_, _, rfl, declared, families⟩ := types.piBeforeRename
      obtain ⟨_, opened, sorts⟩ := opened.beforeLexicalAtFresh domains families
      cases sorts.universeBeforeRename
      obtain ⟨_, run, values⟩ := contexts.evaluateBeforeRename evaluated
      exact ⟨_, _, .synth synthesized (agreement.beforeLexical injective declared domains) opened run, rfl, values⟩
  termination_by structural typed
end

end Tartlet.Proofs
