import Tartlet.Proofs.InstantiatedMotives

/-!
# Formation through computation

The lexical typing of a computation can be followed into the term
that returned its value. The resulting witness keeps the actual saved
slots. The type used to check a returned term may depend on those
slots, so the witness retains the lexical typing judgment.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

inductive DependentCode : Value n → Prop where
  | pi : DependentCode (.pi A C)
  | sigma : DependentCode (.sigma A C)
  | equality : DependentCode (.eq A a b)

private theorem DependentCode.beforeWeakening {value : Value n} (weakened : DependentCode value.weaken) :
    DependentCode value := by
  cases value <;> cases weakened <;> constructor

def TrackedCheck (lexical : SemanticContext slots) (expression : Expr slots)
    (type : Value slots) (term : Term slots) : Prop :=
  Checks lexical expression type term ∧ TrackedType lexical type ∧ type.Supported lexical.Reflected

theorem TrackedCheck.atFormation {lexical : SemanticContext slots}
    (typing : Checks lexical expression type term) (formed : FormsType lexical source code type level)
    (tracked : TrackedContext lexical) : TrackedCheck lexical expression type term :=
  ⟨typing, ((TypingDerivation.formation formed).verified tracked).output.asType,
    formed.evaluates.supported tracked.valueSupport⟩

theorem TrackedCheck.fromChild {lexical : SemanticContext slots}
    {checked : Checks lexical expression type term}
    (edge : TypingDerivation.Child (.check checked) parent) (input : parent.TrackedInput) :
    TrackedCheck lexical expression type term :=
  ⟨checked, (edge.trackedInput input (fun {_} _ supplied => TypingDerivation.verified _ supplied)).2⟩

def InstantiatedTyping (context : SemanticContext n) {slots : Nat} (term : Term slots) (value : Value n) : Prop :=
  ∃ (telescope : Context slots) (lexical : SemanticContext slots) (env : Environment n slots)
    (expression : Expr slots) (type : Value slots),
    Context.WellFormed telescope lexical ∧ Instantiates context telescope env ∧
    (Synthesizes lexical expression term type ∨ TrackedCheck lexical expression type term) ∧ Evaluates env term value

theorem InstantiatedFormation.typed {context : SemanticContext n} {A : Value n}
    (formed : InstantiatedFormation context term A i) : InstantiatedTyping context term A := by
  obtain ⟨_, _, _, _, _, wellFormed, captured, formation, evaluated⟩ := formed
  cases formation with
  | type synthesized _ => exact ⟨_, _, _, _, _, wellFormed, captured, .inl synthesized, evaluated⟩

theorem InstantiatedTyping.renameAmbient {source : SemanticContext n} {target : SemanticContext m}
    {value : Value n} (typed : InstantiatedTyping source term value) (ρ : Renaming n m)
    (move : ∀ {A a}, Denotes source A a → Denotes target (A.rename ρ) (a.rename ρ)) :
    InstantiatedTyping target term (value.rename ρ) := by
  obtain ⟨_, _, _, _, _, lexical, captured, typing, evaluated⟩ := typed
  exact ⟨_, _, _, _, _, lexical, captured.renameAmbient ρ move, typing, evaluated.rename ρ⟩

private theorem Checks.synthesizesCode {context : SemanticContext slots} {env : Environment n slots}
    {value : Value n} (checked : Checks context expression type term) (evaluated : Evaluates env term value)
    (code : DependentCode value) : ∃ actual, Synthesizes context expression term actual := by
  cases checked with
  | conv synthesized _ => exact ⟨_, synthesized⟩
  | lam | cons | zero | add1 | sole | quote | same => cases evaluated <;> cases code

private theorem InstantiatedTyping.ofSynthesis {context : SemanticContext n} {value : Value n}
    (typed : Synthesizes context expression term A) (evaluated : Evaluates context.values term value)
    (ambient : context.WellFormed) : InstantiatedTyping context term value := by
  obtain ⟨_, _, _, lexical, captured, _, synthesized, _⟩ := typed.inSyntacticContext ambient
  exact ⟨_, _, _, _, _, lexical, captured, .inl synthesized, evaluated⟩

/-- A dependent code supplied as an argument has a lexical evaluation
    witness, including when its denotation comes from an earlier scope. -/
theorem _root_.Tartlet.Semantics.Denotes.dependentCodeOrigin {context : SemanticContext n}
    {A value : Value n} (denotes : Denotes context A value) (ambient : context.WellFormed)
    (code : DependentCode value) : ∃ (slots : Nat) (term : Term slots), InstantiatedTyping context term value :=
  match n, context, A, value, denotes with
  | _, _, _, _, .checked typing evaluated => by
    obtain ⟨_, synthesized⟩ := Checks.synthesizesCode typing evaluated code
    exact ⟨_, _, InstantiatedTyping.ofSynthesis synthesized evaluated ambient⟩
  | _, _, _, _, .synthesized typing evaluated =>
    ⟨_, _, InstantiatedTyping.ofSynthesis typing evaluated ambient⟩
  | _, _, _, _, .instantiated lexical captured formed typing _ evaluated =>
    ⟨_, _, _, _, _, _, _, lexical, captured, .inr (TrackedCheck.atFormation typing formed lexical.tracked), evaluated⟩
  | _, _, _, _, .weakenBind binder earlier => by
    obtain ⟨_, _, origin⟩ := earlier.dependentCodeOrigin (ambient.beforeExtension rfl rfl) code.beforeWeakening
    exact ⟨_, _, origin.renameAmbient Fin.succ (.weakenBind binder ·)⟩
  | _, _, _, _, .weakenDefine declared defined earlier => by
    obtain ⟨_, _, origin⟩ := earlier.dependentCodeOrigin (ambient.beforeExtension rfl rfl) code.beforeWeakening
    exact ⟨_, _, origin.renameAmbient Fin.succ (.weakenDefine declared defined ·)⟩
termination_by structural denotes

/-- The elaborated heads introduced by a synthesis rule. -/
def SynthesizingShape : Term slots → Prop
  | .lam _ | .cons _ _ | .zero | .add1 _ | .sole | .quote _ | .same => False
  | _ => True

private theorem InstantiatedTyping.synthesis {context : SemanticContext n} {value : Value n}
    {term : Term slots}
    (typed : InstantiatedTyping context term value) (shape : SynthesizingShape term) :
    ∃ (telescope : Context slots) (lexical : SemanticContext slots) (env : Environment n slots)
      (expression : Expr slots) (type : Value slots),
      Context.WellFormed telescope lexical ∧ Instantiates context telescope env ∧
      Synthesizes lexical expression term type ∧ Evaluates env term value := by
  obtain ⟨_, _, _, _, _, wellFormed, captured, typing, evaluated⟩ := typed
  cases typing with
  | inl synthesized => exact ⟨_, _, _, _, _, wellFormed, captured, synthesized, evaluated⟩
  | inr checked =>
    cases checked.1 with
    | conv synthesized _ => exact ⟨_, _, _, _, _, wellFormed, captured, synthesized, evaluated⟩
    | lam | cons | zero | add1 | sole | quote | same => exact shape.elim

def InstantiatedSynthesis (context : SemanticContext n) {slots : Nat} (term : Term slots)
    (value type : Value n) : Prop :=
  ∃ (telescope : Context slots) (lexical : SemanticContext slots) (env : Environment n slots)
    (expression : Expr slots) (lexicalType : Value slots),
    Context.WellFormed telescope lexical ∧ Instantiates context telescope env ∧
    Synthesizes lexical expression term lexicalType ∧ Evaluates env term value ∧ Value.Reevaluates env lexicalType type

def InstantiatedChecking (context : SemanticContext n) {slots : Nat} (term : Term slots)
    (value type : Value n) : Prop :=
  ∃ (telescope : Context slots) (lexical : SemanticContext slots) (env : Environment n slots)
    (expression : Expr slots) (lexicalType : Value slots),
    Context.WellFormed telescope lexical ∧ Instantiates context telescope env ∧
    TrackedCheck lexical expression lexicalType term ∧ Evaluates env term value ∧ Value.Reevaluates env lexicalType type

theorem InstantiatedChecking.typed {context : SemanticContext n} {value : Value n}
    (checking : InstantiatedChecking context term value type) : InstantiatedTyping context term value := by
  obtain ⟨_, _, _, _, _, lexical, captured, checked, run, _⟩ := checking
  exact ⟨_, _, _, _, _, lexical, captured, .inr checked, run⟩

theorem InstantiatedChecking.denotes {context : SemanticContext n} {type value : Value n}
    (checking : InstantiatedChecking context term value type) (ambient : context.WellFormed)
    (valid : ValidType context type) : Denotes context type value := by
  obtain ⟨_, _, _, _, _, lexical, captured, checked, run, replayed⟩ := checking
  exact checked.1.denotesAtReplay run captured lexical ambient checked.2.1 checked.2.2 replayed valid

theorem InstantiatedChecking.reformedDenotation {context : SemanticContext n} {type value : Value n}
    (checking : InstantiatedChecking context term value type) (ambient : context.WellFormed) :
    ∃ revised, ValidType context revised ∧ Denotes context revised value ∧ Conversion.TypesAgree revised type := by
  obtain ⟨_, _, _, _, _, lexical, captured, checked, run, replayed⟩ := checking
  obtain ⟨_, _, original, agreement, valid, denotes⟩ :=
    checked.1.denotesInReformedInstantiation run captured lexical ambient checked.2.1 checked.2.2
  cases replayed.deterministic original
  exact ⟨_, valid, denotes, agreement.symm⟩

/-- Conversion is valid after instantiating every lexical slot. The
    underlying evaluation and its returned value are shared. -/
theorem InstantiatedChecking.conversion {context : SemanticContext n} {value : Value n}
    (checking : InstantiatedChecking context term value expected) (shape : SynthesizingShape term)
    (ambient : context.WellFormed) :
    ∃ actual, InstantiatedSynthesis context term value actual ∧ Conversion.TypesAgree actual expected := by
  obtain ⟨_, _, _, _, _, lexical, captured, ⟨checked, expectedType, _⟩, run, replayed⟩ := checking
  cases checked with
  | conv synthesized agrees =>
    have tracked := lexical.tracked
    have actual := ((TypingDerivation.synth synthesized).verified tracked).output
    have compare : DiagonalTypeComparison _ _ _ _ := TrackedType.compare tracked.computed actual expectedType agrees
    obtain ⟨_, _, replayL, replayR, compare⟩ :=
      captured.replayAgreement lexical ambient actual.stable expectedType.stable compare
    cases replayed.deterministic replayR
    exact ⟨_, ⟨_, _, _, _, _, lexical, captured, synthesized, run, replayL⟩, compare⟩
  | lam | cons | zero | add1 | sole | quote | same => exact shape.elim

theorem InstantiatedSynthesis.typed {context : SemanticContext n} {value : Value n}
    (synthesis : InstantiatedSynthesis context term value type) : InstantiatedTyping context term value := by
  obtain ⟨_, _, _, _, _, lexical, captured, typed, run, _⟩ := synthesis
  exact ⟨_, _, _, _, _, lexical, captured, .inl typed, run⟩

theorem InstantiatedSynthesis.denotes {context : SemanticContext n} {type value : Value n}
    (synthesis : InstantiatedSynthesis context term value type) (ambient : context.WellFormed)
    (valid : ValidType context type) : Denotes context type value := by
  obtain ⟨_, _, _, _, _, lexical, captured, synthesized, run, replayed⟩ := synthesis
  have tracked := lexical.tracked
  have expected := ((TypingDerivation.synth synthesized).verified tracked).output
  have support := synthesized.supportedType tracked.typeSupport tracked.valueSupport
  obtain ⟨_, read⟩ := expected.readsType tracked.computed
  have checked := Checks.conv synthesized (Conversion.TypesAgree.refl read)
  exact checked.denotesAtReplay run captured lexical ambient expected support replayed valid

theorem InstantiatedSynthesis.validAtUniverse {context : SemanticContext n} {value : Value n}
    (synthesis : InstantiatedSynthesis context term value (.universe level)) (ambient : context.WellFormed) :
    ValidType context value :=
  (synthesis.denotes ambient (.formed (.type (.universe _) (.universe _)))).validType

theorem InstantiatedSynthesis.lookup {context : SemanticContext n} {value type : Value n}
    (synthesis : InstantiatedSynthesis context (.var slot) value type) (ambient : context.WellFormed) :
    ValidType context type ∧ Denotes context type value := by
  obtain ⟨_, _, _, _, _, lexical, captured, synthesized, run, replayed⟩ := synthesis
  cases synthesized
  cases run
  exact (captured.replayedSlot lexical ambient slot replayed).validity

inductive InstantiatedSlot (context : SemanticContext n) (type value : Value n) : Prop where
  | argument : ValidType context type → Denotes context type value → InstantiatedSlot context type value
  | definition : ValidType context type → InstantiatedChecking context body value type → InstantiatedSlot context type value

theorem InstantiatedSynthesis.variableSource {context : SemanticContext n} {value type : Value n}
    (synthesis : InstantiatedSynthesis context (.var slot) value type) (ambient : context.WellFormed) :
    InstantiatedSlot context type value := by
  obtain ⟨_, _, _, _, _, lexical, captured, synthesized, run, replayed⟩ := synthesis
  cases synthesized
  cases run
  cases captured.replayedSlot lexical ambient slot replayed with
  | argument valid denotes => exact .argument valid denotes
  | definition definition slots formed checked typeRun bodyRun =>
    exact .definition (.instantiated definition slots formed typeRun)
      ⟨_, _, _, _, _, definition, slots, TrackedCheck.atFormation checked formed definition.tracked,
        bodyRun, formed.evaluates.reevaluates typeRun (slots.realizesValues definition)⟩

theorem InstantiatedSynthesis.annotationFormation {context : SemanticContext n} {type value : Value n}
    {annotation body : Term slots}
    (synthesis : InstantiatedSynthesis context (.the annotation body) value type) (ambient : context.WellFormed) :
    (∃ level, InstantiatedFormation context annotation type level) ∧ InstantiatedChecking context body value type := by
  obtain ⟨_, _, _, _, _, lexical, captured, typed, run, replayed⟩ := synthesis
  cases typed with
  | ann formed checked =>
    cases run with
    | the _ bodyRun =>
      obtain ⟨_, typeRun⟩ := formed.evaluatesInInstantiation lexical captured ambient
      have direct := formed.evaluates.reevaluates typeRun (captured.realizesValues lexical)
      cases replayed.deterministic direct
      exact ⟨⟨_, _, _, _, _, _, lexical, captured, formed, typeRun⟩, ⟨_, _, _, _, _, lexical, captured,
        TrackedCheck.atFormation checked formed lexical.tracked, bodyRun, replayed⟩⟩

private theorem validReplayedFormation {context : SemanticContext n} {lexical : SemanticContext slots}
    {env : Environment n slots} {D : Value slots} {type : Value n}
    (formed : FormsType lexical expression term D level) (wellFormed : Context.WellFormed telescope lexical)
    (captured : Instantiates context telescope env) (ambient : context.WellFormed)
    (replayed : Value.Reevaluates env D type) : ValidType context type := by
  obtain ⟨_, run⟩ := formed.evaluatesInInstantiation wellFormed captured ambient
  cases replayed.deterministic (formed.evaluates.reevaluates run (captured.realizesValues wellFormed))
  exact .instantiated wellFormed captured formed run

/-- Move a checked term into a syntactic telescope while retaining its
    exact evaluation and a formed expected type agreeing with the original. -/
theorem InstantiatedChecking.fromOriginal {context : SemanticContext n} {type value : Value n}
    (checked : Checks context expression type term) (valid : ValidType context type)
    (run : Evaluates context.values term value) (ambient : context.WellFormed) :
    ∃ revised, ValidType context revised ∧ InstantiatedChecking context term value revised ∧
      Conversion.TypesAgree type revised := by
  obtain ⟨_, _, _, lexical, captured, _, revised, expected, support, ⟨_, _, _, formed⟩, _, replayed, agrees⟩ :=
    checked.inSyntacticContext valid ambient
  exact ⟨_, validReplayedFormation formed lexical captured ambient replayed,
    ⟨_, _, _, _, _, lexical, captured, ⟨revised, expected, support⟩, run, replayed⟩, agrees⟩

theorem InstantiatedSynthesis.fromOriginal {context : SemanticContext n} {type value : Value n}
    (typed : Synthesizes context expression term type) (run : Evaluates context.values term value)
    (ambient : context.WellFormed) :
    ∃ revised, InstantiatedSynthesis context term value revised ∧ Conversion.TypesAgree type revised := by
  obtain ⟨_, _, _, lexical, captured, _, synthesized, _, replayed, agrees⟩ := typed.inSyntacticContext ambient
  exact ⟨_, ⟨_, _, _, _, _, lexical, captured, synthesized, run, replayed⟩, agrees⟩

/-- Applying a motive in the captured slots produces the replay of its
    original fiber. The extra annotation supplies synthesis and its
    evaluation leaves the motive's value intact. -/
theorem applyCapturedMotive {context : SemanticContext n} {lexical : SemanticContext slots}
    {env : Environment n slots} {A : Value slots} {F a : Value n}
    (family : FormsFamily lexical expression A motiveTerm motive level)
    (domain : FormsType lexical domainExpr domainTerm A domainLevel)
    (argument : Checks lexical input A argumentTerm) (oldArg : Evaluates lexical.values argumentTerm original)
    (oldFiber : Applies motive original result)
    (wellFormed : Context.WellFormed telescope lexical) (captured : Instantiates context telescope env)
    (ambient : context.WellFormed) (actualMotive : Evaluates env motiveTerm F) (actualArg : Evaluates env argumentTerm a) :
    ∃ B, Applies F a B ∧ Value.Reevaluates env result B := by
  have formed := family.formApplication wellFormed.tracked domain argument oldArg oldFiber
  obtain ⟨_, run⟩ := formed.evaluatesInInstantiation wellFormed captured ambient
  have replay := formed.evaluates.reevaluates run (captured.realizesValues wellFormed)
  cases run with
  | app function evaluated applied =>
    cases function with
    | the _ motiveRun =>
      cases actualMotive.deterministic motiveRun
      cases actualArg.deterministic evaluated
      exact ⟨_, applied, replay⟩

/-- Natural induction has exact type validity in any typed instantiation.
    Its type expression applies the motive to the original target. -/
theorem InstantiatedSynthesis.inductionTypeValid {context : SemanticContext n} {type value : Value n}
    (synthesis : InstantiatedSynthesis context (.indNat target motive base step level) value type)
    (ambient : context.WellFormed) : ValidType context type := by
  obtain ⟨_, _, _, _, _, lexical, captured, typed, _, replayed⟩ := synthesis
  cases typed with
  | indNat checked family _ _ _ evaluated applied =>
    exact validReplayedFormation
      (family.formApplication lexical.tracked (.type .nat .nat) checked evaluated applied)
      lexical captured ambient replayed

/-- The recursive induction call uses the actual motive and step. The
    base and step retain their exact replayed types for following calls. -/
theorem InstantiatedSynthesis.inductionOperands {context : SemanticContext n} {type value : Value n}
    (synthesis : InstantiatedSynthesis context (.indNat target motive base step level) value type)
    (ambient : context.WellFormed) :
    ∃ t M b s Z, InstantiatedChecking context target t .nat ∧ InstantiatedChecking context base b Z ∧
      InstantiatedChecking context step s (indNatStepType M) ∧
      Denotes context (.pi .nat (.syntax .empty (.universe level))) M ∧
      Applies M .zero Z ∧ Applies M t type ∧ Inducts t M b s level value := by
  obtain ⟨_, scope, _, _, _, lexical, captured, typed, run, replayed⟩ := synthesis
  cases typed with
  | indNat subject family zero base next original applied =>
    cases run with
    | indNat _ targetRun motiveRun baseRun stepRun induction =>
      have domain : FormsType scope .nat .nat .nat 0 := .type .nat .nat
      obtain ⟨_, atZero, zeroReplay⟩ := applyCapturedMotive family domain Checks.zero Evaluates.zero zero
        lexical captured ambient motiveRun Evaluates.zero
      obtain ⟨_, atTarget, targetReplay⟩ := applyCapturedMotive family domain subject original applied
        lexical captured ambient motiveRun targetRun
      cases replayed.deterministic targetReplay
      have tracked := lexical.tracked
      have checkedBase := TrackedCheck.fromChild (TypingDerivation.Child.indNatBase
        (t := subject) (M := family) (z := zero) (b := base) (s := next) (ev := original) (atTarget := applied)) tracked
      have checkedStep := TrackedCheck.fromChild (TypingDerivation.Child.indNatStep
        (t := subject) (M := family) (z := zero) (b := base) (s := next) (ev := original) (atTarget := applied)) tracked
      have motiveReplay := family.evaluates.reevaluates motiveRun (captured.realizesValues lexical)
      have motiveDenotes := family.denotesNaturalMotiveInInstantiation lexical captured ambient motiveRun
      exact ⟨_, _, _, _, _, ⟨_, _, _, _, _, lexical, captured, TrackedCheck.atFormation subject domain tracked,
        targetRun, .nat⟩, ⟨_, _, _, _, _, lexical, captured, checkedBase, baseRun, zeroReplay⟩,
        ⟨_, _, _, _, _, lexical, captured, checkedStep, stepRun, RelatedMotive.stepTypeReplay motiveReplay⟩,
        motiveDenotes, atZero, atTarget, induction⟩

theorem InstantiatedSynthesis.emptyEliminationTypeValid {context : SemanticContext n} {type value : Value n}
    (synthesis : InstantiatedSynthesis context (.indAbsurd target result level) value type)
    (ambient : context.WellFormed) : ValidType context type := by
  obtain ⟨_, _, _, _, _, lexical, captured, typed, _, replayed⟩ := synthesis
  cases typed with
  | indAbsurd _ formed => exact validReplayedFormation formed lexical captured ambient replayed

/-- For transport along an explicitly annotated equality, the exact
    type is formed by applying the motive to its right endpoint. -/
theorem InstantiatedSynthesis.annotatedTransportTypeValid {context : SemanticContext n} {type value : Value n}
    (synthesis : InstantiatedSynthesis context (.replace (.the (.eq carrier first last) proof) motive base level)
      value type) (ambient : context.WellFormed) : ValidType context type := by
  obtain ⟨_, _, _, _, _, lexical, captured, typed, _, replayed⟩ := synthesis
  cases typed with
  | replace proof family _ _ applied =>
    cases proof with
    | ann formed _ =>
      cases formed with
      | type formed run =>
        cases formed with
        | eq carrierForms _ endpoint =>
          cases run with
          | eq carrierEval _ endpointEval =>
            cases carrierEval.deterministic carrierForms.evaluates
            exact validReplayedFormation (family.formApplication lexical.tracked carrierForms endpoint endpointEval applied)
              lexical captured ambient replayed

theorem InstantiatedSynthesis.transportOperands {context : SemanticContext n} {type value : Value n}
    (synthesis : InstantiatedSynthesis context (.replace proof motive base level) value type)
    (ambient : context.WellFormed) :
    ∃ p M v A a b X, InstantiatedSynthesis context proof p (.eq A a b) ∧
      InstantiatedChecking context base v X ∧ Applies M a X ∧ Applies M b type ∧ Transports p M v level value ∧
      (p = .same → Conversion.TypesAgree X type) := by
  obtain ⟨_, _, _, _, _, lexical, captured, typed, run, replayed⟩ := synthesis
  cases typed with
  | replace proof family start base finish =>
    cases run with
    | replace _ proofRun motiveRun baseRun transported =>
      obtain ⟨_, _, _, _, _, proofType, first, last, baseType, result, same⟩ :=
        captured.transportTypes lexical ambient proof family start finish proofRun motiveRun
      cases replayed.deterministic result
      have checkedBase := TrackedCheck.fromChild (TypingDerivation.Child.replaceBase
        (p := proof) (M := family) (start := start) (b := base) (finish := finish)) lexical.tracked
      exact ⟨_, _, _, _, _, _, _, ⟨_, _, _, _, _, lexical, captured, proof, proofRun, proofType⟩,
        ⟨_, _, _, _, _, lexical, captured, checkedBase, baseRun, baseType⟩, first, last, transported, same⟩

/-- The transport result has a valid type once the equality operand
    supplies its carrier and right endpoint. Both come from the exact
    replay of the proof's synthesized type. -/
theorem InstantiatedSynthesis.transportTypeValid {context : SemanticContext n} {type value : Value n}
    (synthesis : InstantiatedSynthesis context (.replace proof motive base level) value type)
    (ambient : context.WellFormed)
    (equality : ∀ {p A a b}, InstantiatedSynthesis context proof p (.eq A a b) →
      ValidType context A ∧ Denotes context A b) :
    ValidType context type := by
  obtain ⟨_, _, _, _, _, lexical, captured, typed, run, replayed⟩ := synthesis
  cases typed with
  | replace proof family start base finish =>
    cases run with
    | replace _ proofRun motiveRun baseRun transported =>
      obtain ⟨_, _, _, _, _, proofType, _, last, _, resultReplay, _⟩ :=
        captured.transportTypes lexical ambient proof family start finish proofRun motiveRun
      cases replayed.deterministic resultReplay
      have synthProof : InstantiatedSynthesis context _ _ _ :=
        ⟨_, _, _, _, _, lexical, captured, proof, proofRun, proofType⟩
      obtain ⟨valid, endpoint⟩ := equality synthProof
      have tracked := lexical.tracked
      have carrier := ((TypingDerivation.synth proof).verified tracked).output.equalityParts.1
      have support := (proof.supportedType tracked.typeSupport tracked.valueSupport).1
      cases proofType with
      | eq carrierReplay _ _ =>
        exact family.validFiberInInstantiation lexical captured ambient carrier support carrierReplay motiveRun
          valid endpoint last

/-- Both operands of an application keep their replayed types, and
    the caller's synthesized type is the codomain at the actual argument. -/
theorem InstantiatedSynthesis.application {context : SemanticContext n} {type value : Value n}
    (synthesis : InstantiatedSynthesis context (.app function argument) value type) (ambient : context.WellFormed) :
    ∃ f a A C, InstantiatedSynthesis context function f (.pi A C) ∧
      InstantiatedChecking context argument a A ∧ AppliesClosure C a type ∧ Applies f a value := by
  obtain ⟨_, _, _, _, _, lexical, captured, typed, run, replayed⟩ := synthesis
  cases typed with
  | app fn checked oldArg oldFiber =>
    cases run with
    | app fnRun argRun applied =>
      have arg := TrackedCheck.fromChild
        (TypingDerivation.Child.appArgument (f := fn) (a := checked) (ev := oldArg) (app := oldFiber)) lexical.tracked
      obtain ⟨_, _, _, domain, fiber, opened, result⟩ :=
        captured.applicationTypes lexical ambient fn checked oldArg oldFiber argRun
      cases replayed.deterministic result
      exact ⟨_, _, _, _, ⟨_, _, _, _, _, lexical, captured, fn, fnRun, .pi domain fiber⟩,
        ⟨_, _, _, _, _, lexical, captured, arg, argRun, domain⟩, opened, applied⟩

/-- An explicit function type supplies formation of the exact type of
    its application, regardless of how the function body computes. -/
theorem InstantiatedSynthesis.annotatedApplicationTypeValid {context : SemanticContext n} {type value : Value n}
    (synthesis : InstantiatedSynthesis context (.app (.the (.pi domain codomain) function) argument) value type)
    (ambient : context.WellFormed) : ValidType context type := by
  obtain ⟨_, _, _, _, typedFunction, typedArgument, applied, _⟩ := synthesis.application ambient
  obtain ⟨⟨_, formation⟩, _⟩ := typedFunction.annotationFormation ambient
  obtain ⟨valid, fiber⟩ := formation.pi
  exact fiber (typedArgument.denotes ambient valid) applied

theorem InstantiatedSynthesis.firstProjection {context : SemanticContext n} {type value : Value n}
    (synthesis : InstantiatedSynthesis context (.car pair) value type) (ambient : context.WellFormed) :
    ∃ p C, InstantiatedSynthesis context pair p (.sigma type C) ∧ ProjectsFirst p value := by
  obtain ⟨_, _, _, _, _, lexical, captured, typed, run, replayed⟩ := synthesis
  cases typed with
  | car pair =>
    cases run with
    | car pairRun first =>
      have expected := ((TypingDerivation.synth pair).verified lexical.tracked).output
      obtain ⟨_, _, replay, _, _⟩ := captured.replayAgreement lexical ambient expected.stable expected.stable
        (DiagonalTypeComparison.identical expected.stable)
      cases replay with
      | sigma domain fiber =>
        cases replayed.deterministic domain
        exact ⟨_, _, ⟨_, _, _, _, _, lexical, captured, pair, pairRun, .sigma domain fiber⟩, first⟩

theorem InstantiatedSynthesis.secondProjection {context : SemanticContext n} {type value : Value n}
    (synthesis : InstantiatedSynthesis context (.cdr pair) value type) (ambient : context.WellFormed) :
    ∃ p a A C, InstantiatedSynthesis context pair p (.sigma A C) ∧
      ProjectsFirst p a ∧ InstantiatedSynthesis context (.car pair) a A ∧
      AppliesClosure C a type ∧ ProjectsSecond p value := by
  obtain ⟨_, _, _, _, _, lexical, captured, typed, run, replayed⟩ := synthesis
  cases typed with
  | cdr pair oldPair oldFirst oldFiber =>
    cases run with
    | cdr pairRun second =>
      obtain ⟨_, first⟩ := second.firstExists
      obtain ⟨_, _, _, domain, fiber, opened, result⟩ :=
        captured.secondProjectionTypes lexical ambient pair oldPair oldFirst oldFiber pairRun first
      cases replayed.deterministic result
      exact ⟨_, _, _, _, ⟨_, _, _, _, _, lexical, captured, pair, pairRun, .sigma domain fiber⟩,
        first, ⟨_, _, _, _, _, lexical, captured, .car pair, .car pairRun first, domain⟩, opened, second⟩

theorem InstantiatedSynthesis.annotatedFirstTypeValid {context : SemanticContext n} {type value : Value n}
    (synthesis : InstantiatedSynthesis context (.car (.the (.sigma domain codomain) pair)) value type)
    (ambient : context.WellFormed) : ValidType context type := by
  obtain ⟨_, _, typedPair, _⟩ := synthesis.firstProjection ambient
  obtain ⟨⟨_, formation⟩, _⟩ := typedPair.annotationFormation ambient
  exact formation.sigma.1

theorem InstantiatedSynthesis.annotatedSecondTypeValid {context : SemanticContext n} {type value : Value n}
    (synthesis : InstantiatedSynthesis context (.cdr (.the (.sigma domain codomain) pair)) value type)
    (ambient : context.WellFormed) : ValidType context type := by
  obtain ⟨_, _, _, _, typedPair, _, first, applied, _⟩ := synthesis.secondProjection ambient
  obtain ⟨⟨_, formation⟩, _⟩ := typedPair.annotationFormation ambient
  obtain ⟨domainValid, fiber⟩ := formation.sigma
  exact fiber (first.denotes ambient domainValid) applied

theorem InstantiatedTyping.replayedSynthesis {context : SemanticContext n} {value : Value n}
    (typed : InstantiatedTyping context term value) (shape : SynthesizingShape term)
    (ambient : context.WellFormed) : ∃ type, InstantiatedSynthesis context term value type := by
  obtain ⟨_, _, _, _, _, lexical, captured, synthesized, evaluated⟩ := typed.synthesis shape
  have expected := ((TypingDerivation.synth synthesized).verified lexical.tracked).output
  obtain ⟨_, _, replay, _, _⟩ := captured.replayAgreement lexical ambient expected.stable expected.stable
    (DiagonalTypeComparison.identical expected.stable)
  exact ⟨_, _, _, _, _, _, lexical, captured, synthesized, evaluated, replay⟩

/-- An application justifies its exact function value at the replayed
    function type, and its exact argument at a formed code convertible
    to the replayed domain. The application premise is the actual run. -/
theorem InstantiatedTyping.applicationOperands {context : SemanticContext n} {value : Value n}
    (typed : InstantiatedTyping context (.app function argument) value) (ambient : context.WellFormed) :
    ∃ F a A C Q, InstantiatedSynthesis context function F (.pi A C) ∧ InstantiatedTyping context argument a ∧
      ValidType context Q ∧ Denotes context Q a ∧ Conversion.TypesAgree Q A ∧ Applies F a value := by
  obtain ⟨_, synthesis⟩ := typed.replayedSynthesis trivial ambient
  obtain ⟨_, _, _, _, function, argument, _, applied⟩ := synthesis.application ambient
  obtain ⟨_, valid, denotes, agrees⟩ := argument.reformedDenotation ambient
  exact ⟨_, _, _, _, _, function, argument.typed, valid, denotes, agrees, applied⟩

theorem InstantiatedTyping.piFormation {context : SemanticContext n} {A : Value n}
    (typed : InstantiatedTyping context (.pi domain body) (.pi A C)) :
    ∃ i, InstantiatedFormation context (.pi domain body) (.pi A C) i := by
  obtain ⟨_, _, _, _, _, wellFormed, captured, synthesized, evaluated⟩ := typed.synthesis trivial
  cases synthesized with
  | pi domainForms bodyForms =>
    exact ⟨_, _, _, _, _, _, wellFormed, captured,
      .type (.pi domainForms bodyForms) (.pi _ domainForms.evaluates), evaluated⟩

theorem InstantiatedTyping.sigmaFormation {context : SemanticContext n} {A : Value n}
    (typed : InstantiatedTyping context (.sigma domain body) (.sigma A C)) :
    ∃ i, InstantiatedFormation context (.sigma domain body) (.sigma A C) i := by
  obtain ⟨_, _, _, _, _, wellFormed, captured, synthesized, evaluated⟩ := typed.synthesis trivial
  cases synthesized with
  | sigma domainForms bodyForms =>
    exact ⟨_, _, _, _, _, _, wellFormed, captured,
      .type (.sigma domainForms bodyForms) (.sigma _ domainForms.evaluates), evaluated⟩

theorem InstantiatedTyping.equalityFormation {context : SemanticContext n} {A a b : Value n}
    (typed : InstantiatedTyping context (.eq carrier first last) (.eq A a b)) :
    ∃ i, InstantiatedFormation context (.eq carrier first last) (.eq A a b) i := by
  obtain ⟨_, _, _, _, _, wellFormed, captured, synthesized, evaluated⟩ := typed.synthesis trivial
  cases synthesized with
  | eq carrierForms firstChecks lastChecks =>
    obtain ⟨_, run, _⟩ := wellFormed.tracked.evalSynth (.eq carrierForms firstChecks lastChecks)
    exact ⟨_, _, _, _, _, _, wellFormed, captured, .type (.eq carrierForms firstChecks lastChecks) run, evaluated⟩

theorem InstantiatedTyping.annotationBody {context : SemanticContext n} {value : Value n}
    (typed : InstantiatedTyping context (.the annotation body) value) :
    InstantiatedTyping context body value := by
  obtain ⟨_, _, _, _, _, wellFormed, captured, synthesized, evaluated⟩ := typed.synthesis trivial
  cases synthesized with
  | ann formed checked =>
    cases evaluated with
    | the _ run =>
      exact ⟨_, _, _, _, _, wellFormed, captured,
        .inr (TrackedCheck.atFormation checked formed wellFormed.tracked), run⟩

inductive InstantiatedLambda (context : SemanticContext n) : Closure n → Value n → Prop where
  | checked {env : Environment n slots} {lexical : SemanticContext slots} {D : Value slots}
      (wellFormed : Context.WellFormed telescope lexical) (captured : Instantiates context telescope env)
      (typing : TrackedCheck lexical expression (.pi D C) (.lam body))
      (domain : Value.Reevaluates env D A) (codomain : Closure.Reevaluates env C E) :
      InstantiatedLambda context (.syntax env body) (.pi A E)

theorem InstantiatedChecking.lambdaOrigin {context : SemanticContext n} {closure : Closure n} {type : Value n}
    (typed : InstantiatedChecking context (.lam body) (.lam closure) type) :
    InstantiatedLambda context closure type := by
  obtain ⟨_, _, _, _, _, wellFormed, captured, ⟨checked, expected, support⟩, run, replay⟩ := typed
  cases checked with
  | conv impossible _ => cases impossible
  | lam opened bodyChecks =>
    cases run
    cases replay with
    | pi domain codomain =>
      exact .checked wellFormed captured ⟨.lam opened bodyChecks, expected, support⟩ domain codomain

/-- Rechecking a lambda body under its captured argument keeps the actual
    evaluation and gives a type convertible to the computed codomain. -/
theorem InstantiatedLambda.beta {context : SemanticContext n}
    {env : Environment n slots} {A Q a type value : Value n} {E : Closure n}
    (origin : InstantiatedLambda context (.syntax env body) (.pi A E)) (ambient : context.WellFormed)
    (suppliedType : ValidType context Q) (suppliedAgrees : Conversion.TypesAgree Q A)
    (argument : Denotes context Q a) (fiber : AppliesClosure E a type)
    (evaluated : Evaluates (env.extend a) body value) :
    ∃ revised, ValidType context revised ∧
      InstantiatedChecking context body value revised ∧ Conversion.TypesAgree type revised := by
  cases origin with
  | checked wellFormed captured known domainReplay closureReplay =>
    obtain ⟨typing, expected, supported⟩ := known
    cases typing with
    | conv impossible _ => cases impossible
    | lam opened checked =>
      obtain ⟨_, domain, _, _⟩ := expected.piParts
      obtain ⟨_, bodyType, bodySupport⟩ := wellFormed.tracked.openPiInput expected supported opened
      obtain ⟨_, _, _, lexical, comparison, supplied, _, _⟩ :=
        captured.reformBinder wellFormed ambient domain supported.1 domainReplay suppliedType suppliedAgrees argument
      obtain ⟨_, _, _, _, formed, rechecked, tracked, support, agrees⟩ :=
        comparison.reformCheck bodyType bodySupport checked
      obtain ⟨_, _, original, revised, agreement⟩ :=
        comparison.replayAgreement supplied lexical ambient bodyType.stable tracked.stable agrees
      have actual := opened.reevaluates fiber (.lam (closureReplay.underExtension a)) (.neutral (.var 0))
      cases original.deterministic actual
      exact ⟨_, validReplayedFormation formed lexical supplied ambient revised,
        ⟨_, _, _, _, _, lexical, supplied, ⟨rechecked, tracked, support⟩, evaluated, revised⟩, agreement⟩

/-- The caller can use any valid function type convertible to the one
    recorded for the closure. Applying that closure transports the
    caller's result type through its actual beta step. -/
theorem InstantiatedLambda.betaAtConvertibleType {context : SemanticContext n}
    {env : Environment n slots} {A B Q a type value : Value n} {C D : Closure n}
    (origin : InstantiatedLambda context (.syntax env body) (.pi B D)) (ambient : context.WellFormed)
    (callerType : ValidType context (.pi A C)) (closureType : ValidType context (.pi B D))
    (types : Conversion.TypesAgree (.pi A C) (.pi B D))
    (supplied : ValidType context Q) (argument : Denotes context Q a) (domain : Conversion.TypesAgree Q A)
    (fiber : AppliesClosure C a type) (evaluated : Evaluates (env.extend a) body value) :
    ∃ revised, ValidType context revised ∧
      InstantiatedChecking context body value revised ∧ Conversion.TypesAgree type revised := by
  obtain ⟨_, opened, same⟩ := callerType.piFiberAgreement closureType ambient types supplied argument domain fiber
  obtain ⟨_, valid, rechecked, agreement⟩ :=
    origin.beta ambient supplied (domain.trans types.piDomains) argument opened evaluated
  exact ⟨_, valid, rechecked, same.trans agreement⟩

/-- A call to an annotated lambda retains the caller's computed fiber,
    including when evaluation computed the annotation. -/
theorem InstantiatedSynthesis.annotatedBeta {context : SemanticContext n} {value type : Value n}
    {annotation argument : Term slots} {body : Term (slots + 1)}
    (typing : InstantiatedSynthesis context (.app (.the annotation (.lam body)) argument) value type)
    (ambient : context.WellFormed) :
    ∃ revised, ValidType context revised ∧
      InstantiatedChecking context body value revised ∧ Conversion.TypesAgree type revised := by
  obtain ⟨_, _, domain, codomain, function, supplied, fiber, applied⟩ := typing.application ambient
  obtain ⟨_, checked⟩ := function.annotationFormation ambient
  obtain ⟨_, _, saved, _, _, lexical, captured, lambda, run, typeReplay⟩ := checked
  cases run with
  | lam body =>
    have checked : InstantiatedChecking context (.lam body) (.lam (.syntax saved body)) (.pi domain codomain) :=
      ⟨_, _, _, _, _, lexical, captured, lambda, .lam body, typeReplay⟩
    cases applied with
    | beta evaluated =>
      obtain ⟨_, valid, argument, agrees⟩ := supplied.reformedDenotation ambient
      exact checked.lambdaOrigin.beta ambient valid agrees argument fiber evaluated

theorem InstantiatedTyping.annotatedBeta {context : SemanticContext n} {value : Value n}
    (typed : InstantiatedTyping context (.app (.the annotation (.lam body)) argument) value)
    (ambient : context.WellFormed) : InstantiatedTyping context body value := by
  obtain ⟨_, root⟩ := typed.replayedSynthesis trivial ambient
  obtain ⟨_, _, result, _⟩ := root.annotatedBeta ambient
  exact result.typed

theorem InstantiatedTyping.pairFields {context : SemanticContext n} {a b : Value n}
    (typed : InstantiatedTyping context (.cons first last) (.pair a b)) :
    InstantiatedTyping context first a ∧ InstantiatedTyping context last b := by
  obtain ⟨_, _, _, _, _, wellFormed, captured, typing, evaluated⟩ := typed
  rcases typing with impossible | ⟨checked, expected, support⟩
  · cases impossible
  cases checked with
  | conv impossible _ => cases impossible
  | cons firstChecks ev atFirst lastChecks =>
    have input : (TypingDerivation.check (.cons firstChecks ev atFirst lastChecks)).TrackedInput :=
      ⟨wellFormed.tracked, expected, support⟩
    have first := TrackedCheck.fromChild
      (TypingDerivation.Child.pairHead (first := firstChecks) (ev := ev) (app := atFirst) (tail := lastChecks)) input
    have last := TrackedCheck.fromChild
      (TypingDerivation.Child.pairTail (first := firstChecks) (ev := ev) (app := atFirst) (tail := lastChecks)) input
    cases evaluated with
    | cons firstEval lastEval =>
      exact ⟨⟨_, _, _, _, _, wellFormed, captured, .inr first, firstEval⟩,
        ⟨_, _, _, _, _, wellFormed, captured, .inr last, lastEval⟩⟩

theorem InstantiatedTyping.annotatedFirst {context : SemanticContext n} {value : Value n}
    (typed : InstantiatedTyping context (.car (.the annotation (.cons first last))) value) :
    InstantiatedTyping context first value := by
  obtain ⟨_, _, _, _, _, wellFormed, captured, synthesized, evaluated⟩ := typed.synthesis trivial
  cases synthesized with
  | car pair =>
    cases evaluated with
    | car pairEval projected =>
      cases pairEval with
      | the _ body =>
        cases body with
        | cons firstEval lastEval =>
          cases projected
          have annotated : InstantiatedTyping context (.the annotation (.cons first last)) (.pair value _) :=
            ⟨_, _, _, _, _, wellFormed, captured, .inl pair, .the _ (.cons firstEval lastEval)⟩
          exact annotated.annotationBody.pairFields.1

theorem InstantiatedTyping.annotatedSecond {context : SemanticContext n} {value : Value n}
    (typed : InstantiatedTyping context (.cdr (.the annotation (.cons first last))) value) :
    InstantiatedTyping context last value := by
  obtain ⟨_, _, _, _, _, wellFormed, captured, synthesized, evaluated⟩ := typed.synthesis trivial
  cases synthesized with
  | cdr pair _ _ _ =>
    cases evaluated with
    | cdr pairEval projected =>
      cases pairEval with
      | the _ body =>
        cases body with
        | cons firstEval lastEval =>
          cases projected
          have annotated : InstantiatedTyping context (.the annotation (.cons first last)) (.pair _ value) :=
            ⟨_, _, _, _, _, wellFormed, captured, .inl pair, .the _ (.cons firstEval lastEval)⟩
          exact annotated.annotationBody.pairFields.2

theorem InstantiatedTyping.transportBase {context : SemanticContext n} {value : Value n}
    (typed : InstantiatedTyping context (.replace proof motive base i) value)
    (computes : ∀ type head, value ≠ .neutral type head) :
    InstantiatedTyping context base value := by
  obtain ⟨_, _, _, _, _, wellFormed, captured, synthesized, evaluated⟩ := typed.synthesis trivial
  cases synthesized with
  | replace proofTyping family atLeft checked atRight =>
    have base := TrackedCheck.fromChild (TypingDerivation.Child.replaceBase
      (p := proofTyping) (M := family) (start := atLeft) (b := checked) (finish := atRight)) wellFormed.tracked
    cases evaluated with
    | replace _ _ _ baseEval transported =>
      cases transported with
      | same => exact ⟨_, _, _, _, _, wellFormed, captured, .inr base, baseEval⟩
      | neutral => exact (computes _ _ rfl).elim

theorem InstantiatedTyping.zeroInductionBase {context : SemanticContext n} {value : Value n}
    (typed : InstantiatedTyping context (.indNat .zero motive base step i) value) :
    InstantiatedTyping context base value := by
  obtain ⟨_, _, _, _, _, wellFormed, captured, synthesized, evaluated⟩ := typed.synthesis trivial
  cases synthesized with
  | indNat targetTyping family atZero checked stepTyping targetRun atTarget =>
    have base := TrackedCheck.fromChild (TypingDerivation.Child.indNatBase (t := targetTyping)
      (M := family) (z := atZero) (b := checked) (s := stepTyping) (ev := targetRun) (atTarget := atTarget))
      wellFormed.tracked
    cases evaluated with
    | indNat _ target _ baseEval _ inducted =>
      cases target
      cases inducted
      exact ⟨_, _, _, _, _, wellFormed, captured, .inr base, baseEval⟩

end Tartlet.Proofs
