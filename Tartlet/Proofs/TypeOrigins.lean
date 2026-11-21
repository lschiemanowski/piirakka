import Tartlet.Proofs.Fundamental

/-!
# Origins of types used in typing

A type origin records how a typing rule obtained an exact semantic type.
For a dependent result it retains the source type, the typed operand,
and the computation that produced the result. Origins also track which
typing derivations can be used to interpret the source and operands.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

private noncomputable def TypingDerivation.complexity : TypingDerivation → Nat
  | .synth (term := term) _ => 2 * sizeOf term
  | .check (term := term) _ => 2 * sizeOf term + 1
  | .formation (term := term) _ => 2 * sizeOf term + 1
  | .motive (term := term) _ => 2 * sizeOf term + 1

private theorem TypingDerivation.Child.complexity_lt (edge : TypingDerivation.Child child parent) :
    child.complexity < parent.complexity := by
  cases edge <;> simp [TypingDerivation.complexity] <;> omega

theorem TypingDerivation.child_wellFounded : WellFounded TypingDerivation.Child :=
  Subrelation.wf (fun edge => edge.complexity_lt) (measure TypingDerivation.complexity).wf

theorem TypingDerivation.earlier_wellFounded : WellFounded (Relation.TransGen TypingDerivation.Child) :=
  TypingDerivation.child_wellFounded.transGen

abbrev TypingDerivation.Earlier := Relation.TransGen TypingDerivation.Child

private theorem TypingDerivation.Earlier.forChild {available : TypingDerivation → Prop}
    (earlier : ∀ {node}, TypingDerivation.Earlier node root → available node)
    (edge : TypingDerivation.Child child root) :
    ∀ {node}, TypingDerivation.Earlier node child → available node :=
  fun path => earlier (path.tail edge)

mutual
  inductive TypeOrigin (available : TypingDerivation → Prop) :
      {n : Nat} → SemanticContext n → Value n → Prop where
    | declaration (slot : Fin n) : TypeOrigin available context (context.types.lookup slot)
    | formed (typing : FormsType context expression term type level)
        (known : available (.formation typing)) : TypeOrigin available context type
    | universe (level : Nat) : TypeOrigin available context (.universe level)
    | nat : TypeOrigin available context .nat
    | absurd : TypeOrigin available context .absurd
    | piDomain (source : TypeOrigin available context (.pi A C)) : TypeOrigin available context A
    | piFiber (source : TypeOrigin available context (.pi A C))
        (argument : OperandOrigin available context A a) (applied : AppliesClosure C a B) :
        TypeOrigin available context B
    | openedPiFiber (source : TypeOrigin available context (.pi A C))
        (applied : AppliesClosure C.weaken A.freshNeutral B) :
        TypeOrigin available (context.bind A) B
    | sigmaDomain (source : TypeOrigin available context (.sigma A C)) : TypeOrigin available context A
    | sigmaFiber (source : TypeOrigin available context (.sigma A C))
        (first : OperandOrigin available context A a) (applied : AppliesClosure C a B) :
        TypeOrigin available context B
    | equalityCarrier (source : TypeOrigin available context (.eq A a b)) : TypeOrigin available context A
    | motiveFiber (motive : MotiveOrigin available context A motiveTerm F i)
        (argument : OperandOrigin available context A a) (applied : Applies F a B) :
        TypeOrigin available context B
    | inductionStep (motive : MotiveOrigin available context .nat motiveTerm F level) :
        TypeOrigin available context (indNatStepType F)

  inductive OperandOrigin (available : TypingDerivation → Prop) :
      {n : Nat} → SemanticContext n → Value n → Value n → Prop where
    | checked (type : TypeOrigin available context A) (typing : Checks context expression A term)
        (evaluation : Evaluates context.values term a) (known : available (.check typing)) :
        OperandOrigin available context A a
    | synthesized (type : TypeOrigin available context A) (typing : Synthesizes context expression term A)
        (evaluation : Evaluates context.values term a) (known : available (.synth typing)) :
        OperandOrigin available context A a
    | first (type : TypeOrigin available context (.sigma A C))
        (pair : OperandOrigin available context (.sigma A C) p) (projection : ProjectsFirst p a) :
        OperandOrigin available context A a
    | equalityLeft (type : TypeOrigin available context (.eq A a b)) : OperandOrigin available context A a
    | equalityRight (type : TypeOrigin available context (.eq A a b)) : OperandOrigin available context A b
    | zero : OperandOrigin available context .nat .zero

  inductive MotiveOrigin (available : TypingDerivation → Prop) :
      {n : Nat} → SemanticContext n → Value n → Term n → Value n → Nat → Prop where
    | formed (domain : TypeOrigin available context A) (typing : FormsFamily context expression A term F i)
        (known : available (.motive typing)) :
        MotiveOrigin available context A term F i
end

/-- A synthesized type draws its source derivations from the strict
    subderivations of synthesis. The exception is lookup, whose source
    is the declaration in the surrounding context. -/
theorem _root_.Tartlet.Semantics.Synthesizes.typeOrigin {context : SemanticContext n}
    (typed : Synthesizes context expression term type)
    (earlier : ∀ {node}, TypingDerivation.Earlier node (.synth typed) → available node) :
    TypeOrigin available context type :=
  match typed with
  | .var slot => .declaration slot
  | .universe _ | .nat | .atom | .trivial | .absurd | .pi .. | .sigma .. | .eq .. => .universe _
  | .ann formed body =>
    .formed formed (earlier (.single (.annType (A := formed) (t := body))))
  | .indAbsurd target formed =>
    .formed formed (earlier (.single (.indAbsurdType (p := target) (A := formed))))
  | .app function argument evaluated applied =>
    let functionType := function.typeOrigin (TypingDerivation.Earlier.forChild earlier
      (.appFunction (f := function) (a := argument) (ev := evaluated) (app := applied)))
    .piFiber functionType (.checked (.piDomain functionType) argument evaluated
      (earlier (.single (.appArgument (f := function) (a := argument) (ev := evaluated) (app := applied)))))
      applied
  | .car pair =>
    .sigmaDomain (pair.typeOrigin (TypingDerivation.Earlier.forChild earlier (.carPair (p := pair))))
  | .cdr pair evaluated first applied =>
    let edge := TypingDerivation.Child.cdrPair (p := pair) (ev := evaluated) (first := first) (app := applied)
    let pairType := pair.typeOrigin (TypingDerivation.Earlier.forChild earlier edge)
    .sigmaFiber pairType (.first pairType (.synthesized pairType pair evaluated (earlier (.single edge))) first) applied
  | .indNat target motive atZero base step evaluated applied =>
    let motiveEdge := TypingDerivation.Child.indNatMotive
      (t := target) (M := motive) (z := atZero) (b := base) (s := step) (ev := evaluated) (atTarget := applied)
    let targetEdge := TypingDerivation.Child.indNatTarget
      (t := target) (M := motive) (z := atZero) (b := base) (s := step) (ev := evaluated) (atTarget := applied)
    .motiveFiber (.formed .nat motive (earlier (.single motiveEdge)))
      (.checked .nat target evaluated (earlier (.single targetEdge))) applied
  | .replace proof motive atLeft base atRight =>
    let proofEdge := TypingDerivation.Child.replaceProof
      (p := proof) (M := motive) (start := atLeft) (b := base) (finish := atRight)
    let motiveEdge := TypingDerivation.Child.replaceMotive
      (p := proof) (M := motive) (start := atLeft) (b := base) (finish := atRight)
    let proofType := proof.typeOrigin (TypingDerivation.Earlier.forChild earlier proofEdge)
    .motiveFiber (.formed (.equalityCarrier proofType) motive (earlier (.single motiveEdge)))
      (.equalityRight proofType) atRight
termination_by structural typed

/-- Checking and motive formation take an external type. The other two
    judgments compute their type or form it from source syntax. -/
inductive InputOrigin (available : TypingDerivation → Prop) : TypingDerivation → Prop where
  | synth : InputOrigin available (.synth typed)
  | formation : InputOrigin available (.formation typed)
  | check (expected : TypeOrigin available context type) :
      InputOrigin available (.check (typed : Checks context expression type term))
  | motive (domain : TypeOrigin available context type) :
      InputOrigin available (.motive (typed : FormsFamily context expression type term value level))

/-- Each premise gets its input from a specific earlier premise of the
    rule or from the input of the rule itself. -/
theorem InputOrigin.forChild (input : InputOrigin available parent)
    (edge : TypingDerivation.Child child parent)
    (earlier : ∀ {node}, TypingDerivation.Earlier node parent → available node) :
    InputOrigin available child := by
  cases edge <;> first | exact .synth | exact .formation | skip
  case annBody _ _ _ _ _ body _ _ _ annotation =>
    exact .check (.formed annotation (earlier (.single (.annType (A := annotation) (t := body)))))
  case appArgument _ _ _ _ _ argument _ _ _ function _ evaluated _ applied =>
    exact .check (.piDomain (function.typeOrigin (TypingDerivation.Earlier.forChild earlier
      (.appFunction (f := function) (a := argument) (ev := evaluated) (app := applied)))))
  case eqLeft _ _ _ _ _ lhs _ _ _ carrier _ _ rhs =>
    exact .check (.formed carrier (earlier (.single (.eqCarrier (A := carrier) (a := lhs) (b := rhs)))))
  case eqRight _ _ _ _ _ rhs _ _ _ carrier _ _ lhs =>
    exact .check (.formed carrier (earlier (.single (.eqCarrier (A := carrier) (a := lhs) (b := rhs)))))
  case indNatTarget => exact .check .nat
  case indNatMotive => exact .motive .nat
  case indNatBase _ _ _ _ _ base _ _ target _ _ _ _ motive atZero _ _ step _ evaluated _ atTarget =>
    have known := earlier (.single (.indNatMotive
      (t := target) (M := motive) (z := atZero) (b := base) (s := step) (ev := evaluated) (atTarget := atTarget)))
    exact .check (.motiveFiber (.formed .nat motive known) .zero atZero)
  case indNatStep _ _ _ _ _ step _ _ target _ _ _ motive _ atZero _ _ base _ evaluated _ atTarget =>
    exact .check (.inductionStep (.formed .nat motive (earlier (.single (.indNatMotive
      (t := target) (M := motive) (z := atZero) (b := base) (s := step) (ev := evaluated) (atTarget := atTarget))))))
  case replaceMotive _ _ _ _ _ _ _ motive _ _ _ _ proof _ start _ _ base _ finish =>
    exact .motive (.equalityCarrier (proof.typeOrigin (TypingDerivation.Earlier.forChild earlier
      (.replaceProof (p := proof) (M := motive) (start := start) (b := base) (finish := finish)))))
  case replaceBase _ _ _ _ _ base _ _ _ _ _ proof _ _ _ _ motive start _ finish =>
    let proofEdge := TypingDerivation.Child.replaceProof
      (p := proof) (M := motive) (start := start) (b := base) (finish := finish)
    let motiveEdge := TypingDerivation.Child.replaceMotive
      (p := proof) (M := motive) (start := start) (b := base) (finish := finish)
    let type := proof.typeOrigin (TypingDerivation.Earlier.forChild earlier proofEdge)
    exact .check (.motiveFiber (.formed (.equalityCarrier type) motive (earlier (.single motiveEdge)))
      (.equalityLeft type) start)
  case indAbsurdTarget => exact .check .absurd
  case lambdaBody =>
    rename_i opened
    cases input with
    | check type => exact .check (.openedPiFiber type opened)
  case pairHead =>
    cases input with
    | check type => exact .check (.sigmaDomain type)
  case pairTail _ _ _ _ _ tail _ _ _ first _ evaluated _ applied =>
    cases input with
    | check type =>
      have known := earlier (.single (.pairHead (first := first) (ev := evaluated) (app := applied) (tail := tail)))
      exact .check (.sigmaFiber type (.checked (.sigmaDomain type) first evaluated known) applied)
  case successor => exact .check .nat

theorem InputOrigin.checkComparison {context : SemanticContext n}
    {typed : Synthesizes context expression term actual} {agrees : Conversion.TypesAgree actual expected}
    (input : InputOrigin available (.check (.conv typed agrees)))
    (earlier : ∀ {node}, TypingDerivation.Earlier node (.check (.conv typed agrees)) → available node) :
    TypeOrigin available context actual ∧ TypeOrigin available context expected := by
  cases input with
  | check type =>
    exact ⟨typed.typeOrigin (TypingDerivation.Earlier.forChild earlier (.convTerm (t := typed) (eqv := agrees))), type⟩

theorem InputOrigin.motiveComparison {context : SemanticContext n}
    {typed : Synthesizes context expression term (.pi actual codomain)}
    {agrees : Conversion.TypesAgree actual expected}
    {opened : AppliesClosure codomain.weaken expected.freshNeutral (.universe level)}
    {evaluated : Evaluates context.values term value}
    (input : InputOrigin available (.motive (.synth typed agrees opened evaluated)))
    (earlier : ∀ {node}, TypingDerivation.Earlier node (.motive (.synth typed agrees opened evaluated)) → available node) :
    TypeOrigin available context actual ∧ TypeOrigin available context expected := by
  cases input with
  | motive domain =>
    exact ⟨.piDomain (typed.typeOrigin (TypingDerivation.Earlier.forChild earlier
      (.synthMotiveTerm (t := typed) (eqv := agrees) (opened := opened) (ev := evaluated)))), domain⟩

theorem InputOrigin.endpointComparison {context : SemanticContext n}
    {agrees : Conversion.ValuesAgree A a b}
    (input : InputOrigin available (.check (.same (context := context) agrees))) :
    TypeOrigin available context A ∧ OperandOrigin available context A a ∧ OperandOrigin available context A b := by
  cases input with
  | check type => exact ⟨.equalityCarrier type, .equalityLeft type, .equalityRight type⟩

theorem InputOrigin.forDescendant (input : InputOrigin available root)
    (earlier : ∀ {node}, TypingDerivation.Earlier node root → available node)
    (path : TypingDerivation.Descendant leaf root) :
    InputOrigin available leaf ∧ (∀ {node}, TypingDerivation.Earlier node leaf → available node) := by
  induction path with
  | root => exact ⟨input, fun path => earlier path⟩
  | within edge _ ih =>
    exact ih (input.forChild edge earlier) (TypingDerivation.Earlier.forChild earlier edge)

end Tartlet.Proofs
