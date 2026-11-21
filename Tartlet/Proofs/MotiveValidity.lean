import Tartlet.Proofs.ContextCorrectness

/-!
# Validity of motive results

A synthesizing motive is opened at the eliminator's domain. Replay
shows that it also yields the same universe when opened at its own
declared domain. This justifies checking the motive at a function
type with a constant universe codomain.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

private theorem FormsFamily.checksFunction {context : SemanticContext n} {domain : Value n}
    (family : FormsFamily context expression domain term motive level)
    (opens : ∀ {e t A C}, Synthesizes context e t (.pi A C) →
      (∃ result, AppliesClosure C.weaken A.freshNeutral result) ∧ Closure.Reevaluates context.values C C)
    (saved : Environment n slots) :
    Checks context expression (.pi domain (.syntax saved (.universe level))) term := by
  cases family with
  | lam body =>
    cases body with
    | type typing _ =>
      exact .lam (.beta (.universe level)) (.conv typing (Conversion.TypesAgree.refl (.universe level)))
  | synth typing domains opened _ =>
    obtain ⟨⟨_, openedAtDeclared⟩, closure⟩ := opens typing
    cases RelatedMotive.universe_of_opened closure Fin.succ opened openedAtDeclared
    obtain ⟨_, _, declared, expected, agree⟩ := domains
    have functionType : Conversion.TypesAgree _ (.pi domain (.syntax saved (.universe level))) :=
      ⟨_, _, .pi declared openedAtDeclared (.universe level),
        .pi expected (.beta (.universe level)) (.universe level),
        NormalEq.pi agree (NormalEq.refl _)⟩
    exact .conv typing functionType

theorem FormsFamily.checksFunctionInTrackedContext {context : SemanticContext n} {domain : Value n}
    (tracked : TrackedContext context) (family : FormsFamily context expression domain term motive level)
    (saved : Environment n slots) : Checks context expression (.pi domain (.syntax saved (.universe level))) term := by
  apply FormsFamily.checksFunction family _ saved
  intro _ _ _ _ typing
  have type := ((TypingDerivation.synth typing).verified tracked).output
  have support := typing.supportedType tracked.typeSupport tracked.valueSupport
  obtain ⟨_, opened, _, _, _⟩ := tracked.openPiAtFresh type support
  obtain ⟨_, _, _, replay⟩ := type.piParts
  exact ⟨⟨_, opened⟩, replay⟩

/-- Applying a formed motive is a type expression in its original scope.
    The annotation supplies synthesis for a motive written as a lambda. -/
theorem _root_.Tartlet.Semantics.FormsFamily.formApplication {context : SemanticContext n} {domain : Value n}
    (tracked : TrackedContext context) (family : FormsFamily context expression domain term motive level)
    (domainForms : FormsType context domainExpr domainTerm domain domainLevel)
    (argument : Checks context argumentExpr domain argumentTerm) (evaluated : Evaluates context.values argumentTerm a)
    (applied : Applies motive a result) :
    FormsType context (.app (.the (.pi domainExpr (.universe level)) expression) argumentExpr)
      (.app (.the (.pi domainTerm (.universe level)) term) argumentTerm) result level := by
  have annotation : FormsType context (.pi domainExpr (.universe level)) (.pi domainTerm (.universe level))
      (.pi domain (.syntax context.values (.universe level))) (max domainLevel (level + 1)) :=
    .type (.pi domainForms (.type (.universe level) (.universe level))) (.pi _ domainForms.evaluates)
  have checked := FormsFamily.checksFunctionInTrackedContext tracked family context.values
  exact .type (.app (.ann annotation checked) argument evaluated (.beta (.universe level)))
    (.app (.the _ family.evaluates) evaluated applied)

/-- Applying an accepted motive to a denoted argument produces a valid
    type, also when the motive's declared domain is merely convertible
    to the eliminator's domain. -/
theorem validFamilyFiber_of_tracking {context : SemanticContext n} {domain : Value n}
    (tracked : TrackedContext context) (valid : ValidType context domain)
    (family : FormsFamily context expression domain term motive level)
    (argument : Denotes context domain value) (applied : Applies motive value result) :
    ValidType context result := by
  obtain ⟨_, domainDenotes⟩ := valid.denotesUniverse
  refine validMotiveApplication_of_denotes domainDenotes
    (.checked (FormsFamily.checksFunctionInTrackedContext tracked family (.extend .empty domain)) family.evaluates)
    argument applied

/-- Motive application preserves exact type validity in any well-formed
    context. A corresponding context provides the computation of the
    opening at the motive's declared domain. -/
theorem validFamilyFiber {context : SemanticContext n} {domain : Value n}
    (wellFormed : context.WellFormed) (valid : ValidType context domain)
    (family : FormsFamily context expression domain term motive level)
    (argument : Denotes context domain value) (applied : Applies motive value result) :
    ValidType context result := by
  obtain ⟨_, domainDenotes⟩ := valid.denotesUniverse
  refine validMotiveApplication_of_denotes domainDenotes
    (.checked (FormsFamily.checksFunction family ?_ (.extend .empty domain)) family.evaluates) argument applied
  intro _ _ _ _ typing
  obtain ⟨_, contexts, tracked⟩ := wellFormed.represented
  obtain ⟨_, typed, layout⟩ := contexts.synthesize typing
  cases layout with
  | pi domains closures =>
    have type := ((TypingDerivation.synth typed).verified tracked).output
    have support := typed.supportedType tracked.typeSupport tracked.valueSupport
    obtain ⟨_, opened, _, _, _⟩ := tracked.openPiAtFresh type support
    obtain ⟨_, original, _⟩ := opened.reindexLexical (closures.symm.rename Fin.succ) domains.symm.fresh
    have replay := typing.replaysType wellFormed.replays.2 wellFormed.replays.1
    cases replay with
    | pi _ fiber => exact ⟨⟨_, original⟩, fiber⟩

end Tartlet.Proofs
