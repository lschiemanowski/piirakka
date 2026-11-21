import Tartlet.Proofs.ExactContextTracking
import Tartlet.Proofs.NaturalPredecessor

/-!
# Exact denotation of a recursive natural induction

The step is declared immediately after the motive. Its annotation
then captures just the motive, matching the evaluator's step type.
The base and target fill later slots. The lexical induction term
evaluates to the result of the given recursive computation.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

/-- A typed motive computes an exact type at every denoted natural number. -/
theorem naturalMotiveApplies {context : SemanticContext n} {M number : Value n}
    (motive : Denotes context (.pi .nat (.syntax .empty (.universe level))) M)
    (target : Denotes context .nat number) (ambient : context.WellFormed) :
    ∃ A, Applies M number A ∧ ValidType context A := by
  let lexical := (SemanticContext.empty.bind (.pi .nat (.syntax .empty (.universe level)))).bind .nat
  let telescope : Context 2 := .bind (.bind .empty (.pi .nat (.universe level))) .nat
  let env : Environment n 2 := .extend (.extend .empty M) number
  have wellFormed : Context.WellFormed telescope lexical :=
    .bind (.bind .empty (naturalMotiveFormation level)) (.type .nat .nat)
  have captured : Instantiates context telescope env :=
    .bind (.bind .empty (.pi _ .nat) motive) .nat target
  have targetCheck : Checks lexical (.var 0) .nat (.var 0) :=
    .conv (.var 0) (Conversion.TypesAgree.refl .nat)
  have formed := formedMotiveApplication (context := lexical) (index := 1) rfl rfl targetCheck (.var 0)
  obtain ⟨_, evaluated⟩ := formed.evaluatesInInstantiation wellFormed captured ambient
  have valid := ValidType.instantiated wellFormed captured formed evaluated
  cases evaluated with
  | app function argument run =>
    cases function
    cases argument
    exact ⟨_, run, valid⟩

theorem _root_.Tartlet.Semantics.Inducts.denotesResult
    {context : SemanticContext n} {number M b s Z A result : Value n}
    (run : Inducts number M b s level result)
    (numberDenotes : Denotes context .nat number)
    (motiveDenotes : Denotes context (.pi .nat (.syntax .empty (.universe level))) M)
    (baseDenotes : Denotes context Z b) (stepDenotes : Denotes context (indNatStepType M) s)
    (atZero : Applies M .zero Z) (atNumber : Applies M number A) :
    Denotes context A result := by
  let motiveType : Value 0 := .pi .nat (.syntax .empty (.universe level))
  let withMotive := SemanticContext.empty.bind motiveType
  let withStep := withMotive.bind (indNatStepType (withMotive.values.lookup 0))
  let baseType : Value 2 := .neutral (.universe level) (.app (.var 1) ⟨.nat, .zero⟩)
  let withBase := withStep.bind baseType
  let lexical := withBase.bind .nat
  obtain ⟨_, stepFormation⟩ := indNatStepFormation level
  have baseFormation : FormsType withStep (.app (.var 1) .zero) (.app (.var 1) .zero) baseType level :=
    formedMotiveApplication rfl rfl Checks.zero Evaluates.zero
  have wf : Context.WellFormed
      (.bind (.bind (.bind (.bind .empty (.pi .nat (.universe level))) indNatStepTerm) (.app (.var 1) .zero)) .nat)
      lexical :=
    .bind (.bind (.bind (.bind .empty (naturalMotiveFormation level)) stepFormation) baseFormation)
      (.type .nat .nat)
  have captures := Instantiates.bind
    (Instantiates.bind (Instantiates.bind (Instantiates.bind .empty (.pi (.universe level) .nat) motiveDenotes)
      (.pi _ .nat) stepDenotes) (.app (.var 1) .zero atZero) baseDenotes) .nat numberDenotes
  have natural : Conversion.TypesAgree (.nat : Value 4) .nat := Conversion.TypesAgree.refl .nat
  have family : FormsFamily lexical (.var 3) .nat (.var 3) (lexical.values.lookup 3) level :=
    .synth (.var 3) natural (.beta (.universe level)) (.var 3)
  have baseCheck : Checks lexical (.var 1)
      (.neutral (.universe level) (.app (.var 3) ⟨.nat, .zero⟩)) (.var 1) :=
    .conv (.var 1) (Conversion.TypesAgree.refl (.neutral (.app (.var 3) .zero)))
  obtain ⟨_, stepRead⟩ := (wf.tracked.declaration 2).readsType wf.tracked.computed
  have stepCheck : Checks lexical (.var 2) (indNatStepType (lexical.values.lookup 3)) (.var 2) :=
    .conv (.var 2) (Conversion.TypesAgree.refl stepRead)
  have targetCheck : Checks lexical (.var 0) .nat (.var 0) := .conv (.var 0) natural
  have resultFormation := formedMotiveApplication (context := lexical) (index := 3) rfl rfl targetCheck (.var 0)
  have synthesized := Synthesizes.indNat targetCheck family
    (.neutral (.beta (.universe level))) baseCheck stepCheck (.var 0) (.neutral (.beta (.universe level)))
  have resultRead : ReadsType (.neutral (.universe level) (.app (.var 3) ⟨.nat, lexical.values.lookup 0⟩))
      (.app (.var 3) (.var 0)) := .neutral (.app (.var 3) (.neutral trivial (.var 0)))
  exact .instantiated wf captures resultFormation (.conv synthesized (Conversion.TypesAgree.refl resultRead))
    (.app (.var 3) (.var 0) atNumber) (.indNat level (.var 0) (.var 3) (.var 1) (.var 2) run)

end Tartlet.Proofs
