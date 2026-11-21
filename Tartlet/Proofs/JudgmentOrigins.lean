import Tartlet.Proofs.TrackedContext

/-!
# Origins of typing inputs and outputs

A typing premise may get its expected type from another premise.
The tracked inputs follow those dependencies. In particular, the
domain of a binder must be tracked before entering its body.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

def TypingDerivation.TrackedInput : TypingDerivation → Prop
  | @TypingDerivation.synth _ context _ _ _ _ | @TypingDerivation.formation _ context _ _ _ _ _ =>
    TrackedContext context
  | @TypingDerivation.check _ context _ expected _ _ | @TypingDerivation.motive _ context _ expected _ _ _ _ =>
    TrackedContext context ∧ TrackedType context expected ∧ expected.Supported context.Reflected

def TypingDerivation.TrackedOutput : TypingDerivation → Prop
  | @TypingDerivation.synth _ context _ _ result _ => TrackedType context result
  | @TypingDerivation.check .. => True
  | @TypingDerivation.formation _ context _ _ code level _ => TrackedOperand context (.universe level) code
  | @TypingDerivation.motive _ context _ domain _ family level _ =>
    TrackedOperand context (.pi domain (.constant (.universe level))) family

structure TypingDerivation.Verified (node : TypingDerivation) : Prop where
  comparisons : LocalComparisons node
  output : node.TrackedOutput

def TypingDerivation.EarlierVerification (root : TypingDerivation) : Prop :=
  ∀ {child}, TypingDerivation.Earlier child root → child.TrackedInput → child.Verified

theorem TypingDerivation.EarlierVerification.forChild {child root : TypingDerivation}
    (verified : root.EarlierVerification) (edge : Child child root) : child.EarlierVerification :=
  fun path => verified (path.tail edge)

theorem TrackedContext.openPiInput {context : SemanticContext n} {A : Value n} {C : Closure n}
    (tracked : TrackedContext context) (type : TrackedType context (.pi A C))
    (support : (Value.pi A C).Supported context.Reflected)
    (opened : AppliesClosure C.weaken A.freshNeutral B) :
    TrackedContext (context.bind A) ∧ TrackedType (context.bind A) B ∧ B.Supported (context.bind A).Reflected := by
  obtain ⟨_, domain, family, closureReplay⟩ := type.piParts
  have shift : ∀ slot, context.Reflected slot → (context.bind A).Reflected slot.succ :=
    fun _ => SemanticContext.Reflected.extendScope rfl
  have argument : A.freshNeutral.Supported (context.bind A).Reflected :=
    ⟨support.1.rename Fin.succ shift, ⟨_, rfl⟩⟩
  exact ⟨tracked.bind domain support.1, family.openAtFresh closureReplay domain.stable domain.replay
    tracked.computed opened, opened.supported (Closure.Supported.rename support.2 Fin.succ shift) argument⟩

private theorem TrackedContext.motiveFiberInput {context : SemanticContext n} {A F a : Value n}
    (tracked : TrackedContext context) (formed : FormsFamily context expression A term F i)
    (motive : TrackedOperand context (.pi A (.constant (.universe i))) F)
    (argument : TrackedOperand context A a) (support : a.Supported context.Reflected)
    (applied : Applies F a B) : TrackedType context B ∧ B.Supported context.Reflected :=
  ⟨(motive.applyAsMotive argument tracked.computed applied).asType,
    applied.supported (formed.supportedValue tracked.valueSupport) support⟩

set_option maxHeartbeats 650000 in
theorem TypingDerivation.Child.trackedInput {child parent : TypingDerivation}
    (edge : Child child parent) (input : parent.TrackedInput)
    (earlier : parent.EarlierVerification) : child.TrackedInput := by
  cases edge <;> first | exact input | exact input.1 | skip
  case annBody _ _ _ _ _ body _ _ _ annotation =>
    have verified := earlier (.single (.annType (A := annotation) (t := body))) input
    exact ⟨input, verified.output.asType, annotation.evaluates.supported input.valueSupport⟩
  case piCodomain _ _ _ _ _ _ _ codomain _ _ _ domain =>
    have verified := earlier (.single (.piDomain (A := domain) (B := codomain))) input
    exact input.bind verified.output.asType (domain.evaluates.supported input.valueSupport)
  case sigmaCodomain _ _ _ _ _ _ _ codomain _ _ _ domain =>
    have verified := earlier (.single (.sigmaDomain (A := domain) (B := codomain))) input
    exact input.bind verified.output.asType (domain.evaluates.supported input.valueSupport)
  case appArgument _ _ _ _ _ argument _ _ _ function _ evaluated _ applied =>
    have verified := earlier (.single (.appFunction (f := function) (a := argument) (ev := evaluated) (app := applied))) input
    obtain ⟨_, domain, _, _⟩ := verified.output.piParts
    exact ⟨input, domain, (function.supportedType input.typeSupport input.valueSupport).1⟩
  case eqLeft _ _ _ _ _ lhs _ _ _ carrier _ _ rhs =>
    have verified := earlier (.single (.eqCarrier (A := carrier) (a := lhs) (b := rhs))) input
    exact ⟨input, verified.output.asType, carrier.evaluates.supported input.valueSupport⟩
  case eqRight _ _ _ _ _ rhs _ _ _ carrier _ _ lhs =>
    have verified := earlier (.single (.eqCarrier (A := carrier) (a := lhs) (b := rhs))) input
    exact ⟨input, verified.output.asType, carrier.evaluates.supported input.valueSupport⟩
  case indNatTarget => exact ⟨input, TrackedType.nat, True.intro⟩
  case indNatMotive => exact ⟨input, TrackedType.nat, True.intro⟩
  case indNatBase _ _ _ _ _ base _ _ target _ _ _ _ motive atZero _ _ step _ evaluated _ atTarget =>
    have verified := earlier (.single (.indNatMotive
      (t := target) (M := motive) (z := atZero) (b := base) (s := step) (ev := evaluated) (atTarget := atTarget)))
      ⟨input, TrackedType.nat, True.intro⟩
    exact ⟨input, input.motiveFiberInput motive verified.output TrackedOperand.zero True.intro atZero⟩
  case indNatStep _ _ _ _ _ step _ _ target _ _ _ motive _ atZero _ _ base _ evaluated _ atTarget =>
    have verified := earlier (.single (.indNatMotive
      (t := target) (M := motive) (z := atZero) (b := base) (s := step) (ev := evaluated) (atTarget := atTarget)))
      ⟨input, TrackedType.nat, True.intro⟩
    exact ⟨input, verified.output.inductionStepType, ⟨True.intro, True.intro, motive.supportedValue input.valueSupport⟩⟩
  case replaceMotive _ _ _ _ _ _ _ motive _ _ _ _ proof _ start _ _ base _ finish =>
    have verified := earlier (.single (.replaceProof (p := proof) (M := motive) (start := start) (b := base) (finish := finish))) input
    exact ⟨input, verified.output.equalityParts.1, (proof.supportedType input.typeSupport input.valueSupport).1⟩
  case replaceBase _ _ _ _ _ base _ _ _ _ _ proof _ _ _ _ motive start _ finish =>
    have verifiedProof := earlier (.single (.replaceProof
      (p := proof) (M := motive) (start := start) (b := base) (finish := finish))) input
    obtain ⟨carrier, initial, _⟩ := verifiedProof.output.equalityParts
    have support := proof.supportedType input.typeSupport input.valueSupport
    have verifiedMotive := earlier (.single (.replaceMotive
      (p := proof) (M := motive) (start := start) (b := base) (finish := finish))) ⟨input, carrier, support.1⟩
    exact ⟨input, input.motiveFiberInput motive verifiedMotive.output initial support.2.1 start⟩
  case indAbsurdTarget => exact ⟨input, TrackedType.absurd, True.intro⟩
  case lambdaBody =>
    exact input.1.openPiInput input.2.1 input.2.2 (by assumption)
  case pairHead =>
    obtain ⟨_, domain, _, _⟩ := input.2.1.sigmaParts
    exact ⟨input.1, domain, input.2.2.1⟩
  case pairTail _ _ _ _ _ tail _ _ _ first _ evaluated _ applied =>
    obtain ⟨_, domain, family, replay⟩ := input.2.1.sigmaParts
    have verified := earlier (.single (.pairHead (first := first) (ev := evaluated) (app := applied) (tail := tail)))
      ⟨input.1, domain, input.2.2.1⟩
    have argument := input.1.trackCheck first verified.comparisons domain evaluated
    exact ⟨input.1, family.apply replay argument input.1.computed applied,
      applied.supported input.2.2.2 (evaluated.supported input.1.valueSupport)⟩
  case lambdaMotiveBody => exact input.1.bind input.2.1 input.2.2

theorem TypingDerivation.Descendant.trackedInput {leaf top : TypingDerivation}
    (path : Descendant leaf top) (input : top.TrackedInput) (earlier : top.EarlierVerification) :
    leaf.TrackedInput ∧ leaf.EarlierVerification := by
  induction path with
  | root => exact ⟨input, earlier⟩
  | within edge _ ih => exact ih (edge.trackedInput input earlier) (earlier.forChild edge)

end Tartlet.Proofs
