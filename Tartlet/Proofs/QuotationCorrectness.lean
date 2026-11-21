import Tartlet.Proofs.EliminatorRechecking
import Tartlet.Proofs.TypeValidity
import Tartlet.Proofs.VerifiedSessions

/-!
# Read-back rechecks its output

The induction follows the recursive read-back calls. A type code
re-forms at its original universe, a term checks at a comparable
type, and a blocked computation synthesizes at its reconstructed
type. The paired read-backs also give round-trip equivalence.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics Tartlet.Implementation

private def QuoteDerivation.Rechecks : QuoteDerivation → Prop
  | @QuoteDerivation.type n A normal source _ =>
    ∀ {target : SemanticContext n} {level}, AlignedContexts source target →
      TrackedType source A → RuntimeOrigin source (.universe level) A →
      ∃ revised, ReformedReadBackAt target normal level A revised
  | @QuoteDerivation.term n A value normal source _ =>
    ∀ {target : SemanticContext n} {B}, AlignedContexts source target →
      TrackedOperand source A value → TrackedType target B → B.Supported target.Reflected →
      DiagonalTypeComparison source target A B → RecheckedReadBack target normal A B value
  | @QuoteDerivation.neutral n head normal source _ =>
    ∀ {target : SemanticContext n} {A}, AlignedContexts source target →
      SpineOrigin source A head → RuntimeSpine source head → RecheckedNeutral source target normal A head

private def QuoteDerivation.RecheckedChildren (node : QuoteDerivation) : Prop :=
  ∀ {child branch}, QuoteDerivation.Child branch node → QuoteDerivation.Descendant child branch → child.Rechecks

private theorem recheckMotive {source target : SemanticContext n} {A D F : Value n}
    (read : ReadsTerm (.pi A (.constant (.universe level))) F normal)
    (contexts : AlignedContexts source target)
    (original : TrackedOperand source (.pi A (.constant (.universe level))) F)
    (domain : TrackedType target D) (support : D.Supported target.Reflected)
    (domains : DiagonalTypeComparison source target A D)
    (earlier : ∀ {node}, QuoteDerivation.Descendant node (.term source read) → node.Rechecks) :
    RecheckedMotive source target normal level A D F := by
  cases read with
  | lam opened applied body =>
    have expected : AppliesClosure (Closure.constant (.universe level : Value n)).weaken A.freshNeutral
        (.universe level) := .beta (.var 1)
    cases opened.deterministic expected
    cases body with
    | «universe» _ code =>
      have body := QuoteDerivation.Child.functionBody (context := source) (opened := expected)
        (applied := applied) (body := .universe level code)
      have type := QuoteDerivation.Child.universeCode (context := source.bind A) (i := level) (A := code)
      exact contexts.recheckMotive original domain support domains applied (fun inner tracked =>
        earlier (.within body (.within type .root)) inner tracked.asType tracked.origin)
    | neutral impossible _ => exact impossible.elim
  | neutral impossible _ => exact impossible.elim

private theorem QuoteDerivation.rechecksType {source : SemanticContext n}
    (read : ReadsType A normal) (earlier : (QuoteDerivation.type source read).RecheckedChildren) :
    (QuoteDerivation.type source read).Rechecks := by
  intro target level contexts tracked origin
  have code := origin.typeCode contexts.original.computed .universe
  cases code with
  | terminal tag => exact ⟨_, ReformedReadBackAt.terminal tag read⟩
  | pi stable domainOrigin family =>
    cases read with
    | pi domainRead opened bodyRead =>
      cases tracked.replay with
      | pi domainReplay familyReplay =>
        have domain : TrackedType source _ := ⟨StableOperand.code stable, ⟨_, domainOrigin⟩, domainReplay⟩
        obtain ⟨_, first⟩ := earlier (.piDomain (A := domainRead) (applied := opened) (B := bodyRead))
          .root contexts domain domainOrigin
        obtain ⟨_, body⟩ := contexts.reformBinder domain first family familyReplay opened
          (fun inner body code => earlier (.piBody (A := domainRead) (applied := opened) (B := bodyRead))
            .root inner body code)
        exact ReformedReadBackAt.pi first opened body
  | sigma stable domainOrigin family =>
    cases read with
    | sigma domainRead opened bodyRead =>
      cases tracked.replay with
      | sigma domainReplay familyReplay =>
        have domain : TrackedType source _ := ⟨StableOperand.code stable, ⟨_, domainOrigin⟩, domainReplay⟩
        obtain ⟨_, first⟩ := earlier (.sigmaDomain (A := domainRead) (applied := opened) (B := bodyRead))
          .root contexts domain domainOrigin
        obtain ⟨_, body⟩ := contexts.reformBinder domain first family familyReplay opened
          (fun inner body code => earlier (.sigmaBody (A := domainRead) (applied := opened) (B := bodyRead))
            .root inner body code)
        exact ReformedReadBackAt.sigma first opened body
  | equality _ carrierOrigin _ _ =>
    cases read with
    | eq carrierRead leftRead rightRead =>
      obtain ⟨carrier, left, right⟩ := tracked.equalityParts
      obtain ⟨_, reformed⟩ := earlier (.equalityCarrier (A := carrierRead) (a := leftRead) (b := rightRead))
        .root contexts carrier carrierOrigin
      obtain ⟨expected, support, agreement⟩ := reformed.tracking contexts.revised
      have domains : DiagonalTypeComparison source target _ _ := contexts.compareTypes carrier expected agreement
      exact ReformedReadBackAt.equality reformed
        (earlier (.equalityLeft (A := carrierRead) (a := leftRead) (b := rightRead))
          .root contexts left expected support domains)
        (earlier (.equalityRight (A := carrierRead) (a := leftRead) (b := rightRead))
          .root contexts right expected support domains)
  | neutral spine stable replay operands =>
    cases read with
    | neutral neutralRead =>
      exact (earlier (.typeNeutral (read := neutralRead)) .root contexts spine operands).reforms contexts
        ⟨stable, .neutral spine stable replay operands, replay.type, replay.value⟩

private theorem QuoteDerivation.rechecksTerm {source : SemanticContext n}
    (read : ReadsTerm A value normal) (earlier : (QuoteDerivation.term source read).RecheckedChildren) :
    (QuoteDerivation.term source read).Rechecks := by
  intro target B contexts original expected support types
  have agrees := contexts.typesAgreeAt (StableOperand.type original.stable) original.typeReplay expected.replay types
  cases read with
  | zero =>
    cases RigidType.nat.eq_of_agrees agrees
    exact RecheckedReadBack.zero
  | add1 read =>
    cases RigidType.nat.eq_of_agrees agrees
    exact RecheckedReadBack.add1 (earlier (.successor (p := read)) .root contexts original.predecessor expected support types)
  | sole =>
    cases RigidType.trivial.eq_of_agrees agrees
    exact RecheckedReadBack.sole
  | quote symbol =>
    cases RigidType.atom.eq_of_agrees agrees
    exact RecheckedReadBack.quote symbol
  | same => exact contexts.recheckSame original expected types
  | «universe» level code =>
    cases (RigidType.universe level).eq_of_agrees agrees
    obtain ⟨_, ⟨_, formed, equivalent⟩⟩ :=
      earlier (.universeCode (i := level) (A := code)) .root contexts original.asType original.origin
    exact RecheckedReadBack.code formed equivalent
  | lam opened applied body =>
    exact contexts.recheckLambda original expected support types opened applied (fun inner bodyValue type supported comparable =>
      earlier (.functionBody (opened := opened) (applied := applied) (body := body))
        .root inner bodyValue type supported comparable)
  | pair first fiber second head tail =>
    exact contexts.recheckPair original expected support types first fiber second
      (fun value type supported comparable =>
        earlier (.pairHead (first := first) (applied := fiber) (second := second) (head := head) (tail := tail))
          .root contexts value type supported comparable)
      (fun value type supported comparable =>
        earlier (.pairTail (first := first) (applied := fiber) (second := second) (head := head) (tail := tail))
          .root contexts value type supported comparable)
  | absurd read =>
    cases RigidType.absurd.eq_of_agrees agrees
    obtain ⟨known, _, _, operands⟩ := original.origin.neutralView
    exact (earlier (.termAbsurd (read := read)) .root contexts known.spine operands).checksAbsurd contexts original
  | neutral plain read =>
    obtain ⟨known, stable, replay, operands⟩ := original.origin.neutralView
    exact (earlier (.termNeutral (plain := plain) (read := read)) .root contexts known.spine operands).checks
      contexts ⟨stable, .neutral known.spine stable replay operands, replay.type, replay.value⟩
        original expected support known.conversion types

private theorem QuoteDerivation.rechecksNeutral {source : SemanticContext n}
    (read : ReadsNeutral spine normal) (earlier : (QuoteDerivation.neutral source read).RecheckedChildren) :
    (QuoteDerivation.neutral source read).Rechecks := by
  intro target A contexts origin runtime
  cases read with
  | var => exact RecheckedNeutral.var contexts origin
  | app head argument =>
    cases origin with
    | app headOrigin headStable argumentStable applied =>
      cases runtime with
      | app headRuntime argumentOrigin argumentReplay =>
        have fn := headOrigin.trackedOperand headRuntime contexts.original headStable
        have operand : TrackedOperand source _ _ :=
          ⟨argumentStable, argumentOrigin, argumentReplay.type, argumentReplay.value⟩
        exact RecheckedNeutral.app contexts fn operand
          (earlier (.appHead (head := head) (arg := argument)) .root contexts headOrigin headRuntime) applied
          (fun type support comparison => earlier (.appOperand (head := head) (arg := argument))
            .root contexts operand type support comparison)
  | car head =>
    cases origin with
    | car headOrigin stable =>
      cases runtime with
      | car headRuntime =>
        exact RecheckedNeutral.car contexts (headOrigin.trackedOperand headRuntime contexts.original stable)
          (earlier (.carHead (head := head)) .root contexts headOrigin headRuntime)
  | cdr head =>
    cases origin with
    | cdr headOrigin stable applied =>
      cases runtime with
      | cdr headRuntime =>
        exact RecheckedNeutral.cdr contexts (headOrigin.trackedOperand headRuntime contexts.original stable)
          (earlier (.cdrHead (head := head)) .root contexts headOrigin headRuntime) applied
  | indAbsurd level head code =>
    cases origin with
    | indAbsurd headOrigin stable codeStable =>
      cases runtime with
      | indAbsurd headRuntime codeOrigin codeReplay =>
        cases code with
        | «universe» _ codeRead =>
          have originalCode : TrackedType source _ :=
            ⟨StableOperand.code codeStable, ⟨level, codeOrigin⟩, codeReplay.value⟩
          obtain ⟨_, reformed⟩ :=
            earlier (.absurdOperand (level := level) (head := head) (code := .universe level codeRead))
              (.within (.universeCode (i := level) (A := codeRead)) .root) contexts originalCode codeOrigin
          exact RecheckedNeutral.indAbsurd contexts (headOrigin.trackedOperand headRuntime contexts.original stable)
            originalCode (earlier (.absurdHead (level := level) (head := head) (code := .universe level codeRead))
              .root contexts headOrigin headRuntime) reformed
        | neutral impossible _ => exact impossible.elim
  | indNat level head motive base step =>
    cases origin with
    | indNat headOrigin headStable motiveStable baseStable stepStable atZero atNumber =>
      cases runtime with
      | indNat headRuntime motiveOrigin motiveReplay baseOrigin baseReplay stepOrigin stepReplay =>
        have number := headOrigin.trackedOperand headRuntime contexts.original headStable
        have savedMotive : TrackedOperand source _ _ := ⟨motiveStable, motiveOrigin, motiveReplay.type, motiveReplay.value⟩
        have savedBase : TrackedOperand source _ _ := ⟨baseStable, baseOrigin, baseReplay.type, baseReplay.value⟩
        have savedStep : TrackedOperand source _ _ := ⟨stepStable, stepOrigin, stepReplay.type, stepReplay.value⟩
        exact RecheckedNeutral.indNat contexts number savedMotive savedBase savedStep atZero atNumber
          (earlier (.inductionHead (level := level) (head := head) (motive := motive) (base := base) (step := step))
            .root contexts headOrigin headRuntime)
          (recheckMotive motive contexts savedMotive TrackedType.nat trivial
            (DiagonalTypeComparison.identical (TrackedType.nat (context := source)).stable)
            (earlier (.inductionMotive (level := level) (head := head) (motive := motive) (base := base) (step := step))))
          (fun type support comparison =>
            earlier (.inductionBase (level := level) (head := head) (motive := motive) (base := base) (step := step))
              .root contexts savedBase type support comparison)
          (fun type support comparison =>
            earlier (.inductionStep (level := level) (head := head) (motive := motive) (base := base) (step := step))
              .root contexts savedStep type support comparison)
  | replace level head motive base =>
    cases origin with
    | replace headOrigin headStable motiveStable baseStable atLeft atRight =>
      cases runtime with
      | replace headRuntime motiveOrigin motiveReplay baseOrigin baseReplay =>
        have proof := headOrigin.trackedOperand headRuntime contexts.original headStable
        have savedMotive : TrackedOperand source _ _ := ⟨motiveStable, motiveOrigin, motiveReplay.type, motiveReplay.value⟩
        have savedBase : TrackedOperand source _ _ := ⟨baseStable, baseOrigin, baseReplay.type, baseReplay.value⟩
        exact RecheckedNeutral.replace contexts proof savedMotive savedBase atLeft atRight
          (earlier (.transportHead (level := level) (head := head) (motive := motive) (base := base))
            .root contexts headOrigin headRuntime)
          (fun type support comparison => recheckMotive motive contexts savedMotive type support comparison
            (earlier (.transportMotive (level := level) (head := head) (motive := motive) (base := base))))
          (fun type support comparison =>
            earlier (.transportBase (level := level) (head := head) (motive := motive) (base := base))
              .root contexts savedBase type support comparison)

private theorem QuoteDerivation.rechecks (root : QuoteDerivation) : root.Rechecks := by
  have prove (size : Nat) : ∀ root : QuoteDerivation, root.complexity = size → root.Rechecks := by
    induction size using Nat.strongRecOn with
    | ind size ih =>
      intro node measure
      have earlier : node.RecheckedChildren := by
        intro child branch edge path
        apply ih child.complexity _ child rfl
        rw [← measure]
        exact Nat.lt_of_le_of_lt path.complexity_le edge.complexity_lt
      cases node with
      | type _ read =>
        intro _ _ contexts tracked origin
        exact QuoteDerivation.rechecksType read earlier contexts tracked origin
      | term _ read =>
        intro _ _ contexts tracked expected support types
        exact QuoteDerivation.rechecksTerm read earlier contexts tracked expected support types
      | neutral _ read =>
        intro _ _ contexts spine operands
        exact QuoteDerivation.rechecksNeutral read earlier contexts spine operands
  exact prove _ root rfl

theorem _root_.Tartlet.Semantics.ReadsType.reformsAt {source target : SemanticContext n} {A : Value n}
    (read : ReadsType A normal) (contexts : AlignedContexts source target)
    (tracked : TrackedType source A) (origin : RuntimeOrigin source (.universe level) A) :
    ∃ revised, ReformedReadBackAt target normal level A revised :=
  (QuoteDerivation.type source read).rechecks contexts tracked origin

theorem _root_.Tartlet.Semantics.ReadsType.reforms {source target : SemanticContext n} {A : Value n}
    (read : ReadsType A normal) (contexts : AlignedContexts source target)
    (tracked : TrackedType source A) : ∃ revised, ReformedReadBack target normal A revised := by
  obtain ⟨level, code⟩ := tracked.origin
  obtain ⟨revised, formed⟩ := read.reformsAt contexts tracked code
  exact ⟨revised, level, formed⟩

theorem _root_.Tartlet.Semantics.ReadsTerm.rechecks {source target : SemanticContext n} {A B value : Value n}
    (read : ReadsTerm A value normal) (contexts : AlignedContexts source target)
    (tracked : TrackedOperand source A value) (expected : TrackedType target B)
    (support : B.Supported target.Reflected) (types : DiagonalTypeComparison source target A B) :
    RecheckedReadBack target normal A B value :=
  (QuoteDerivation.term source read).rechecks contexts tracked expected support types

theorem TrackedContext.normalizationResubmits {context : SemanticContext n} (tracked : TrackedContext context)
    (typing : Synthesizes context expression term type)
    (normalized : (normalize context expression).Returns output) :
    (∃ elaborated revisedType, Synthesizes context output.eraseLevels elaborated revisedType ∧
      Conversion.TypesAgree type revisedType) ∧
    (∃ again, (normalize context output.eraseLevels).Returns again ∧ NormalEq output again) := by
  cases normalize_sound normalized with
  | annotated original evaluated typeRead valueRead =>
    obtain ⟨rfl, rfl⟩ := typing.deterministic original
    have originalType := ((TypingDerivation.synth typing).verified tracked).output
    have originalValue := tracked.trackSynthesized typing evaluated
    have contexts := AlignedContexts.refl tracked
    obtain ⟨_, level, reformed⟩ := typeRead.reforms contexts originalType
    obtain ⟨expected, support, agrees⟩ := reformed.tracking tracked
    have rechecked := valueRead.rechecks contexts originalValue expected support
      (contexts.compareTypes originalType expected agrees)
    obtain ⟨⟨_, elaborates, compatible⟩, roundTrip⟩ :=
      Tartlet.Proofs.normalizationResubmits typeRead valueRead ⟨level, reformed⟩ rechecked
    exact ⟨⟨_, _, elaborates, compatible⟩, roundTrip⟩

theorem TrackedContext.normalizationRoundTrip {context : SemanticContext n} (tracked : TrackedContext context)
    (normalized : (normalize context expression).Returns output) :
    ∃ again, (normalize context output.eraseLevels).Returns again ∧ NormalEq output again := by
  cases normalize_sound normalized with
  | annotated synthesis _ _ _ => exact (tracked.normalizationResubmits synthesis normalized).2

theorem TrackedContext.synthesisPreservation {context : SemanticContext n} (tracked : TrackedContext context)
    (typing : Synthesizes context expression term type) (evaluated : Evaluates context.values term value) :
    ∃ normal elaborated, ReadsTerm type value normal ∧ Checks context normal.eraseLevels type elaborated := by
  have verified := (TypingDerivation.synth typing).verified tracked
  have original := tracked.trackSynthesis typing verified.comparisons evaluated
  obtain ⟨normal, read⟩ := original.readsTerm tracked.computed
  have support := typing.supportedType tracked.typeSupport tracked.valueSupport
  obtain ⟨elaborated, checked⟩ := (read.rechecks (AlignedContexts.refl tracked) original verified.output
    support (DiagonalTypeComparison.identical verified.output.stable)).checked
  exact ⟨normal, elaborated, read, checked⟩

/-- In a reachable session the checker accepts every annotated normal
    form at a convertible type, and re-normalizing it gives an equivalent
    annotated normal form. -/
theorem normalizationResubmitsInSession {state : Program.State n}
    (run : Program.Runs program .empty state outputs)
    (typing : Synthesizes state.context expression term type)
    (normalized : (normalize state.context expression).Returns output) :
    (∃ checked, (synth state.context output.eraseLevels).Returns checked ∧
      Conversion.TypesAgree type checked.type) ∧
    (∃ again, (normalize state.context output.eraseLevels).Returns again ∧ NormalEq output again) := by
  obtain ⟨⟨term, inferred, checked, agreement⟩, roundTrip⟩ :=
    (run.preservesTracking TrackedContext.empty).normalizationResubmits typing normalized
  exact ⟨⟨⟨term, inferred⟩, synth_complete checked, agreement⟩, roundTrip⟩

/-- Tracking every well-formed context suffices for the public
    normalization contract, including resubmission and the round trip. -/
theorem normalizationCorrect_of_tracking
    (tracking : ∀ {n} {context : SemanticContext n}, context.WellFormed → TrackedContext context) :
    NormalizationCorrect where
  specification := normalizationSpecification
  total := fun wf typing => (tracking wf).normalizes typing
  rechecks := fun wf typing normalized => ((tracking wf).normalizationResubmits typing normalized).1
  roundTrip := fun wf normalized => (tracking wf).normalizationRoundTrip normalized

theorem synthesisPreservation_of_tracking
    (tracking : ∀ {n} {context : SemanticContext n}, context.WellFormed → TrackedContext context) :
    SynthesisPreservation :=
  fun wf typing evaluated => (tracking wf).synthesisPreservation typing evaluated

end Tartlet.Proofs
