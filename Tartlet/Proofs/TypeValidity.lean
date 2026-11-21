import Tartlet.Proofs.Renaming
import Tartlet.Proofs.RelatedConversion
import Tartlet.Semantics.ContextWellFormed

/-!
# Validity of supplied semantic types

These are the metatheoretic claims about valid types and preservation at a
synthesized type. The validity witnesses are part of context formation.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

/-- Every type synthesized in a well-formed context has a validity witness.
    In particular this includes the declared type of a synthesized definition. -/
def SynthesisTypeValidity : Prop :=
  ∀ {n} {context : SemanticContext n} {expression term type},
    context.WellFormed → Synthesizes context expression term type → ValidType context type

/-- Read-back of an evaluated synthesizing expression gives a term that
    checks at the original synthesized type. -/
def SynthesisPreservation : Prop :=
  ∀ {n} {context : SemanticContext n} {expression term type value},
    context.WellFormed → Synthesizes context expression term type →
    Evaluates context.values term value →
    ∃ normal elaborated, ReadsTerm type value normal ∧ Checks context normal.eraseLevels type elaborated

/-- Applying a syntactic codomain closure to a typed argument preserves
    formation when its body was formed under a binder in the lexical
    telescope. The evaluated argument fills that binder's lexical slot. -/
theorem validInstantiatedFiber
    (lexicalWF : Context.WellFormed telescope lexical)
    (domainForms : FormsType lexical domainTerm.eraseLevels domainTerm lexicalDomain domainLevel)
    (bodyForms : FormsType (lexical.bind lexicalDomain) expression bodyTerm lexicalResult resultLevel)
    (captured : Instantiates context telescope env)
    (domainEvaluates : Evaluates env domainTerm domain)
    (argument : Denotes context domain value)
    (applied : AppliesClosure (.syntax env bodyTerm) value result) :
    ValidType context result := by
  cases applied with
  | beta evaluated =>
    exact .instantiated (.bind lexicalWF domainForms) (.bind captured domainEvaluates argument) bodyForms evaluated

private theorem natAgrees : Conversion.TypesAgree (.nat : Value n) .nat :=
  ⟨.nat, .nat, .nat, .nat, by trivial⟩

theorem formedMotiveApplication {context : SemanticContext n} {index : Fin n}
    (lookupType : context.types.lookup index = .pi .nat (.syntax .empty (.universe level)))
    (lookupValue : context.values.lookup index =
      .neutral (.pi .nat (.syntax .empty (.universe level))) computation)
    (argument : Checks context expression .nat term)
    (evaluated : Evaluates context.values term value) :
    FormsType context (.app (.var index) expression) (.app (.var index) term)
      (.neutral (.universe level) (.app computation ⟨.nat, value⟩)) level := by
  have functionType := Synthesizes.var (context := context) index
  have functionValue := Evaluates.var (env := context.values) index
  rw [lookupType] at functionType
  rw [lookupValue] at functionValue
  exact .type (.app functionType argument evaluated (.beta (.universe level)))
    (.app functionValue evaluated (.neutral (.beta (.universe level))))

def indNatStepTerm : Term 1 :=
  .pi .nat (.pi (.app (.var 1) (.var 0)) (.app (.var 2) (.add1 (.var 1))))

theorem naturalMotiveFormation (level : Nat) :
    FormsType SemanticContext.empty (.pi .nat (.universe level)) (.pi .nat (.universe level))
      (.pi .nat (.syntax .empty (.universe level))) (max 0 (level + 1)) :=
  .type (.pi (.type .nat .nat) (.type (.universe level) (.universe level))) (.pi _ .nat)

theorem indNatStepFormation (level : Nat) :
    let lexical := SemanticContext.empty.bind (.pi .nat (.syntax .empty (.universe level)))
    ∃ levelOfStep, FormsType lexical indNatStepTerm.eraseLevels indNatStepTerm
      (indNatStepType (lexical.values.lookup 0)) levelOfStep := by
  let motiveType : Value 0 := .pi .nat (.syntax .empty (.universe level))
  let lexical := SemanticContext.empty.bind motiveType
  let withPredecessor := lexical.bind .nat
  let hypothesis := Value.neutral (.universe level)
    (.app (.var 1) ⟨.nat, Value.freshNeutral (.nat : Value 1)⟩)
  have hypothesisForms : FormsType withPredecessor (.app (.var 1) (.var 0)) (.app (.var 1) (.var 0)) hypothesis level :=
    formedMotiveApplication rfl rfl (.conv (.var 0) natAgrees) (.var 0)
  have successorForms : FormsType (withPredecessor.bind hypothesis)
      (.app (.var 2) (.add1 (.var 1))) (.app (.var 2) (.add1 (.var 1)))
      (.neutral (.universe level) (.app (.var 2) ⟨.nat, .add1 ((withPredecessor.bind hypothesis).values.lookup 1)⟩))
      level :=
    formedMotiveApplication rfl rfl (.add1 (.conv (.var 1) natAgrees)) (.add1 (.var 1))
  have hypothesisEval : Evaluates withPredecessor.values (.app (.var 1) (.var 0)) hypothesis := by
    cases hypothesisForms with
    | type _ evaluated => exact evaluated
  have innerPi := FormsType.type (.pi hypothesisForms successorForms) (.pi _ hypothesisEval)
  exact ⟨_, .type (.pi (.type .nat .nat) innerPi) (.pi _ .nat)⟩

/-- The step type comes from a lexical telescope with a single parameter
    `M : Π(k : Nat). U_i`. Its instantiation captures the evaluated motive
    in the exact environment constructed by `indNatStepType`. -/
theorem validIndNatStep_of_denotes {context : SemanticContext n}
    (motiveDenotes : Denotes context (.pi .nat (.syntax .empty (.universe level))) motive) :
    ValidType context (indNatStepType motive) := by
  obtain ⟨_, formed⟩ := indNatStepFormation level
  exact .instantiated (Context.WellFormed.bind (type := .pi .nat (.universe level)) .empty (naturalMotiveFormation level))
    (.bind .empty (.pi _ .nat) motiveDenotes) formed (.pi _ .nat)

/-- A lambda motive gives the required denotation directly from the
    formation of its body. -/
theorem validIndNatStep_of_lambda {context : SemanticContext n}
    (formed : FormsFamily context (.lam body) .nat term motive level) :
    ValidType context (indNatStepType motive) := by
  cases formed with
  | lam bodyForms =>
    cases bodyForms with
    | type bodySynth _ =>
      apply validIndNatStep_of_denotes (level := level)
      exact .checked (.lam (.beta (.universe level))
        (.conv bodySynth ⟨.universe level, .universe level, .universe level, .universe level, by rfl⟩))
        (.lam _)
  | synth synthesized => cases synthesized

private theorem FormsFamily.denotesWithRigidDomain {context : SemanticContext n} {domain : Value n}
    (family : FormsFamily context expression domain term motive level) (rigid : RigidType domain)
    (saved : Environment n slots) :
    Denotes context (.pi domain (.syntax saved (.universe level))) motive := by
  cases family with
  | lam body =>
    cases body with
    | type typing _ =>
      exact .checked (.lam (.beta (.universe level))
        (.conv typing (Conversion.TypesAgree.refl (.universe level)))) (.lam _)
  | synth typing domains opened evaluated =>
    cases rigid.eq_of_agrees domains.symm
    obtain ⟨_, _, read, _, _⟩ := domains
    have agreed : Conversion.TypesAgree _ (.pi domain (.syntax saved (.universe level))) :=
      ⟨_, _, .pi read opened (.universe level),
        .pi read (.beta (.universe level)) (.universe level), NormalEq.refl _⟩
    exact .checked (.conv typing agreed) evaluated

/-- The natural-induction step has a valid type for either form of
    motive accepted by the family judgment. -/
theorem validIndNatStep {context : SemanticContext n}
    (family : FormsFamily context expression .nat term motive level) :
    ValidType context (indNatStepType motive) :=
  validIndNatStep_of_denotes (FormsFamily.denotesWithRigidDomain family .nat .empty)

theorem _root_.Tartlet.Semantics.FormsType.denotesInInstantiation {context : SemanticContext n}
    {lexical : SemanticContext slots} {env : Environment n slots} {A : Value n}
    (formed : FormsType lexical expression term type level) (wellFormed : Context.WellFormed telescope lexical)
    (captured : Instantiates context telescope env) (evaluated : Evaluates env term A) :
    Denotes context (.universe level) A := by
  cases formed with
  | type synthesized _ =>
    exact .instantiated wellFormed captured (.type (.universe level) (.universe level))
      (.conv synthesized (Conversion.TypesAgree.refl (.universe level))) (.universe level) evaluated

/-- Formation justifies the exact type value as an inhabitant of its
    universe, also when its formation was instantiated or weakened. -/
theorem _root_.Tartlet.Semantics.ValidType.denotesUniverse {context : SemanticContext n}
    (valid : ValidType context type) : ∃ level, Denotes context (.universe level) type :=
  match n, context, type, valid with
  | _, _, _, .formed (.type typing evaluation) => ⟨_, .synthesized typing evaluation⟩
  | _, _, _, .instantiated wf captured formed evaluation =>
    ⟨_, formed.denotesInInstantiation wf captured evaluation⟩
  | _, _, _, .weakenBind binder prior => by
    obtain ⟨level, denotes⟩ := prior.denotesUniverse
    exact ⟨level, .weakenBind binder denotes⟩
  | _, _, _, .weakenDefine declared body prior => by
    obtain ⟨level, denotes⟩ := prior.denotesUniverse
    exact ⟨level, .weakenDefine declared body denotes⟩
termination_by structural valid

/-- An exact denotation in a universe is sufficient for type validity.
    The one-slot telescope reads the supplied code without evaluating it
    again in a different lexical environment. -/
theorem _root_.Tartlet.Semantics.Denotes.validType {context : SemanticContext n}
    (denotes : Denotes context (.universe level) type) : ValidType context type := by
  have universeForms : FormsType SemanticContext.empty (.universe level) (.universe level)
      (.universe level) (level + 1) := .type (.universe level) (.universe level)
  have wellFormed := Context.WellFormed.bind (type := .universe level) .empty universeForms
  have captured := Instantiates.bind (type := .universe level) .empty (.universe level) denotes
  exact .instantiated wellFormed captured (.type (.var 0) (.var 0)) (.var 0)

theorem _root_.Tartlet.Semantics.ValidType.iff_denotesUniverse {context : SemanticContext n} {A : Value n} :
    ValidType context A ↔ ∃ level, Denotes context (.universe level) A :=
  ⟨ValidType.denotesUniverse, fun ⟨_, denotes⟩ => denotes.validType⟩

/-- The motive's application is itself a type expression in the
    telescope `A : U_k, F : Π(x : A). U_i, x : A`. The instantiation keeps
    the exact arguments and computes the application in those slots. -/
theorem validMotiveApplication_of_denotes {context : SemanticContext n} {domain : Value n}
    (domainDenotes : Denotes context (.universe k) domain)
    (motiveDenotes : Denotes context (.pi domain (.syntax (.extend .empty domain) (.universe level))) motive)
    (argumentDenotes : Denotes context domain argument) (applied : Applies motive argument result) :
    ValidType context result := by
  let typeContext := SemanticContext.empty.bind (.universe k)
  let typeCode : Value 1 := .neutral (.universe k) (.var 0)
  let motiveType : Value 1 := .pi typeCode (.syntax typeContext.values (.universe level))
  let motiveContext := typeContext.bind motiveType
  let argumentContext := motiveContext.bind typeCode.weaken
  have typeForms : FormsType .empty (.universe k) (.universe k) (.universe k) (k + 1) :=
    .type (.universe k) (.universe k)
  have domainForms : FormsType typeContext (.var 0) (.var 0) typeCode k :=
    .type (.var 0) (.var 0)
  have motiveForms : FormsType typeContext (.pi (.var 0) (.universe level))
      (.pi (.var 0) (.universe level)) motiveType (max k (level + 1)) :=
    .type (.pi domainForms (.type (.universe level) (.universe level))) (.pi _ (.var 0))
  have argumentForms : FormsType motiveContext (.var 1) (.var 1) typeCode.weaken k :=
    .type (.var 1) (.var 1)
  have lexicalWF : Context.WellFormed
      (.bind (.bind (.bind .empty (.universe k)) (.pi (.var 0) (.universe level))) (.var 1))
      argumentContext :=
    .bind (.bind (.bind .empty typeForms) motiveForms) argumentForms
  have captured := Instantiates.bind (.bind (.bind .empty (.universe k) domainDenotes)
    (.pi (.universe level) (.var 0)) motiveDenotes) (.var 1) argumentDenotes
  have agrees : Conversion.TypesAgree (typeCode.weaken.weaken) (typeCode.weaken.weaken) :=
    ⟨_, _, .neutral (.var 2), .neutral (.var 2), NormalEq.refl _⟩
  have checked : Checks argumentContext (.var 0) typeCode.weaken.weaken (.var 0) :=
    .conv (.var 0) agrees
  have formed : FormsType argumentContext (.app (.var 1) (.var 0)) (.app (.var 1) (.var 0)) _ level :=
    .type (.app (.var 1) checked (.var 0) (.beta (.universe level)))
      (.app (.var 1) (.var 0) (.neutral (.beta (.universe level))))
  exact .instantiated lexicalWF captured formed (.app (.var 1) (.var 0) applied)

/-- A lambda motive forms its result at every denoted argument. -/
theorem validFamilyFiber_of_lambda {context : SemanticContext n} {domain : Value n}
    (valid : ValidType context domain)
    (family : FormsFamily context (.lam body) domain term motive level)
    (argument : Denotes context domain value) (applied : Applies motive value result) :
    ValidType context result := by
  obtain ⟨_, domainDenotes⟩ := valid.denotesUniverse
  cases family with
  | lam bodyForms =>
    cases bodyForms with
    | type typing _ =>
      have same : Conversion.TypesAgree (.universe level : Value (n + 1)) (.universe level) :=
        ⟨_, _, .universe _, .universe _, NormalEq.refl _⟩
      exact validMotiveApplication_of_denotes domainDenotes
        (.checked (.lam (.beta (.universe level)) (.conv typing same)) (.lam _)) argument applied
  | synth typed => cases typed

/-- For a rigid domain, the conversion premise of family synthesis
    identifies the synthesized domain with the required domain. Its
    recorded opening then supplies the read-back of the codomain. -/
theorem validFamilyFiber_of_rigidDomain {context : SemanticContext n} {domain : Value n}
    (valid : ValidType context domain) (rigid : RigidType domain)
    (family : FormsFamily context expression domain term motive level)
    (argument : Denotes context domain value) (applied : Applies motive value result) :
    ValidType context result := by
  obtain ⟨_, domainDenotes⟩ := valid.denotesUniverse
  exact validMotiveApplication_of_denotes domainDenotes
    (FormsFamily.denotesWithRigidDomain family rigid (.extend .empty domain)) argument applied


/-- The semantic validity lemmas used by the dependent eliminators.
    Each application premise computes the actual semantic type to be
    justified. The argument evidence supplies its declared type. -/
structure DependentTypeValidity : Prop where
  piDomain : ∀ {n} {context : SemanticContext n} {domain codomain},
    context.WellFormed → ValidType context (.pi domain codomain) → ValidType context domain
  piFiber : ∀ {n} {context : SemanticContext n} {domain codomain argument result},
    context.WellFormed → ValidType context (.pi domain codomain) → Denotes context domain argument →
    AppliesClosure codomain argument result → ValidType context result
  sigmaDomain : ∀ {n} {context : SemanticContext n} {domain codomain},
    context.WellFormed → ValidType context (.sigma domain codomain) → ValidType context domain
  sigmaFiber : ∀ {n} {context : SemanticContext n} {domain codomain argument result},
    context.WellFormed → ValidType context (.sigma domain codomain) → Denotes context domain argument →
    AppliesClosure codomain argument result → ValidType context result
  equalityCarrier : ∀ {n} {context : SemanticContext n} {carrier left right},
    context.WellFormed → ValidType context (.eq carrier left right) → ValidType context carrier
  /-- Equality checking reads both endpoints at the carrier type, and
      transport checks the base against the motive at the left endpoint. -/
  equalityLeft : ∀ {n} {context : SemanticContext n} {carrier left right},
    context.WellFormed → ValidType context (.eq carrier left right) → Denotes context carrier left
  equalityRight : ∀ {n} {context : SemanticContext n} {carrier left right},
    context.WellFormed → ValidType context (.eq carrier left right) → Denotes context carrier right
  familyFiber : ∀ {n} {context : SemanticContext n} {expression domain term motive level argument result},
    context.WellFormed → ValidType context domain → FormsFamily context expression domain term motive level →
    Denotes context domain argument → Applies motive argument result → ValidType context result

private theorem universeValid (context : SemanticContext n) (level : Nat) :
    ValidType context (.universe level) :=
  .formed (.type (.universe level) (.universe level))

private theorem synthesizedTypeValid {context : SemanticContext n}
    (dependent : DependentTypeValidity) (wf : context.WellFormed)
    (lookup : ∀ slot, ValidType context (context.types.lookup slot))
    (typed : Synthesizes context expression term type) : ValidType context type :=
  match typed with
  | .var slot => lookup slot
  | .universe _ | .nat | .atom | .trivial | .absurd | .pi .. | .sigma .. | .eq .. =>
    universeValid context _
  | .ann formed _ | .indAbsurd _ formed => .formed formed
  | .app function argument evaluated applied =>
    dependent.piFiber wf (synthesizedTypeValid dependent wf lookup function)
      (.checked argument evaluated) applied
  | .car pair => dependent.sigmaDomain wf (synthesizedTypeValid dependent wf lookup pair)
  | .cdr pair evaluated first applied =>
    dependent.sigmaFiber wf (synthesizedTypeValid dependent wf lookup pair)
      (.synthesized (.car pair) (.car evaluated first)) applied
  | .indNat target motive _ _ _ evaluated applied =>
    validFamilyFiber_of_rigidDomain (.formed (.type .nat .nat)) .nat motive (.checked target evaluated) applied
  | .replace proof motive _ _ applied =>
    let proofType := synthesizedTypeValid dependent wf lookup proof
    dependent.familyFiber wf (dependent.equalityCarrier wf proofType) motive (dependent.equalityRight wf proofType) applied
termination_by structural typed

theorem wellFormedTypes_of_dependent (dependent : DependentTypeValidity)
    {context : SemanticContext n} (wf : context.WellFormed) :
    ∀ slot, ValidType context (context.types.lookup slot) := by
  induction wf with
  | empty => intro slot; exact Fin.elim0 slot
  | bind _ valid ih =>
    refine Fin.cases (.weakenBind valid valid) (fun slot => ?_)
    simpa only [SemanticContext.bind, Environment.lookup, Fin.cases_succ, Environment.weaken, Environment.lookup_rename, Value.weaken]
      using ValidType.weakenBind valid (ih slot)
  | defineChecked _ forms checked evaluated ih =>
    have valid := ValidType.formed forms
    have body := Denotes.checked checked evaluated
    refine Fin.cases (.weakenDefine valid body valid) (fun slot => ?_)
    simpa only [SemanticContext.define, Environment.lookup, Fin.cases_succ, Environment.weaken, Environment.lookup_rename, Value.weaken]
      using ValidType.weakenDefine valid body (ih slot)
  | define prior typed evaluated ih =>
    have valid := synthesizedTypeValid dependent prior ih typed
    have body := Denotes.synthesized typed evaluated
    refine Fin.cases (.weakenDefine valid body valid) (fun slot => ?_)
    simpa only [SemanticContext.define, Environment.lookup, Fin.cases_succ, Environment.weaken, Environment.lookup_rename, Value.weaken]
      using ValidType.weakenDefine valid body (ih slot)

/-- Synthesis yields a valid type once semantic validity of dependent type
    elimination is established. The context induction covers definitions
    whose declared types are themselves obtained by synthesis. -/
theorem synthesisTypeValidity_of_dependent (dependent : DependentTypeValidity) : SynthesisTypeValidity :=
  fun wf typed => synthesizedTypeValid dependent wf (wellFormedTypes_of_dependent dependent wf) typed

end Tartlet.Proofs
