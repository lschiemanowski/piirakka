import Tartlet.Proofs.RelatedElimination
import Tartlet.Proofs.RelatedConversion
import Tartlet.Proofs.RelatedTransport
import Tartlet.Semantics.Typing

/-!
# The logical relation on typing derivations

The induction uses substitution-stable comparisons at three sites:
checking by conversion, checking reflexivity, and forming a synthesizing
motive. Each comparison is requested at the corresponding subderivation
of the original judgment.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

inductive TypingDerivation where
  | synth (typed : Synthesizes context expression term type)
  | check (typed : Checks context expression type term)
  | formation (typed : FormsType context expression term type level)
  | motive (typed : FormsFamily context expression domain term motive level)

inductive TypingDerivation.Child : TypingDerivation → TypingDerivation → Prop where
  | annType : Child (.formation A) (.synth (.ann A t))
  | annBody : Child (.check t) (.synth (.ann A t))
  | piDomain : Child (.formation A) (.synth (.pi A B))
  | piCodomain : Child (.formation B) (.synth (.pi A B))
  | appFunction : Child (.synth f) (.synth (.app f a ev app))
  | appArgument : Child (.check a) (.synth (.app f a ev app))
  | sigmaDomain : Child (.formation A) (.synth (.sigma A B))
  | sigmaCodomain : Child (.formation B) (.synth (.sigma A B))
  | carPair : Child (.synth p) (.synth (.car p))
  | cdrPair : Child (.synth p) (.synth (.cdr p ev first app))
  | eqCarrier : Child (.formation A) (.synth (.eq A a b))
  | eqLeft : Child (.check a) (.synth (.eq A a b))
  | eqRight : Child (.check b) (.synth (.eq A a b))
  | indNatTarget : Child (.check t) (.synth (.indNat t M z b s ev atTarget))
  | indNatMotive : Child (.motive M) (.synth (.indNat t M z b s ev atTarget))
  | indNatBase : Child (.check b) (.synth (.indNat t M z b s ev atTarget))
  | indNatStep : Child (.check s) (.synth (.indNat t M z b s ev atTarget))
  | replaceProof : Child (.synth p) (.synth (.replace p M start b finish))
  | replaceMotive : Child (.motive M) (.synth (.replace p M start b finish))
  | replaceBase : Child (.check b) (.synth (.replace p M start b finish))
  | indAbsurdTarget : Child (.check p) (.synth (.indAbsurd p A))
  | indAbsurdType : Child (.formation A) (.synth (.indAbsurd p A))
  | convTerm : Child (.synth t) (.check (.conv t eqv))
  | lambdaBody : Child (.check t) (.check (.lam opened t))
  | pairHead : Child (.check first) (.check (.cons first ev app tail))
  | pairTail : Child (.check tail) (.check (.cons first ev app tail))
  | successor : Child (.check t) (.check (.add1 t))
  | formedType : Child (.synth s) (.formation (.type s ev))
  | lambdaMotiveBody : Child (.formation B) (.motive (.lam B))
  | synthMotiveTerm : Child (.synth t) (.motive (.synth t eqv opened ev))

inductive TypingDerivation.Descendant : TypingDerivation → TypingDerivation → Prop where
  | root : Descendant node node
  | within : Child child node → Descendant leaf child → Descendant leaf node

/-- Read-back agreement must give a comparison of the interpreted types
    after substitution. The endpoint version uses the carrier relation
    of the substituted equality type. -/
structure LocalComparisons (root : TypingDerivation) : Prop where
  check : ∀ {n m} {context : SemanticContext n} {expression term actual expected}
    {s t leftEnv rightEnv : Environment m n}
    {typed : Synthesizes context expression term actual}
    {agrees : Conversion.TypesAgree actual expected},
    TypingDerivation.Descendant (.check (.conv typed agrees)) root →
    RelatedSubstitution .standard context s t leftEnv rightEnv →
    RelatedTypeAt .standard s s actual → RelatedTypeAt .standard s s expected →
    RelatedTypeComparison s actual expected
  motive : ∀ {n m} {context : SemanticContext n} {expression term actual expected codomain value level}
    {s t leftEnv rightEnv : Environment m n}
    {typed : Synthesizes context expression term (.pi actual codomain)}
    {agrees : Conversion.TypesAgree actual expected}
    {opened : AppliesClosure codomain.weaken expected.freshNeutral (.universe level)}
    {evaluated : Evaluates context.values term value},
    TypingDerivation.Descendant (.motive (.synth typed agrees opened evaluated)) root →
    RelatedSubstitution .standard context s t leftEnv rightEnv →
    RelatedTypeAt .standard s s actual → RelatedTypeAt .standard s s expected →
    RelatedTypeComparison s actual expected
  endpoints : ∀ {n m} {context : SemanticContext n} {A a b : Value n}
    {s t leftEnv rightEnv : Environment m n}
    {agrees : Conversion.ValuesAgree A a b},
    TypingDerivation.Descendant (.check (.same (context := context) agrees)) root →
    RelatedSubstitution .standard context s t leftEnv rightEnv →
    ∀ {L R a' b' c' d'} {carrier : RelatedCandidate L R} {level},
      Value.Reevaluates s A L → Value.Reevaluates t A R →
      Value.Reevaluates s a a' → Value.Reevaluates s b b' →
      InterpretedAt .standard level carrier →
      carrier.holds id a' c' → carrier.holds id b' d' → carrier.holds id a' b'

theorem LocalComparisons.forChild (comparisons : LocalComparisons node)
    (edge : TypingDerivation.Child child node) : LocalComparisons child where
  check := by
    intro _ _ _ _ _ _ _ _ _ _ _ typed agrees site
    exact comparisons.check (typed := typed) (agrees := agrees) (.within edge site)
  motive := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ typed agrees opened evaluated site
    exact comparisons.motive (typed := typed) (agrees := agrees) (opened := opened)
      (evaluated := evaluated) (.within edge site)
  endpoints := by
    intro _ _ _ _ _ _ _ _ _ _ agrees site
    exact comparisons.endpoints (agrees := agrees) (.within edge site)

theorem _root_.Tartlet.Semantics.FormsType.evaluates {context : SemanticContext n}
    (formed : FormsType context expression term type level) : Evaluates context.values term type := by
  cases formed with | type _ evaluated => exact evaluated

theorem _root_.Tartlet.Semantics.FormsFamily.evaluates {context : SemanticContext n}
    (formed : FormsFamily context expression domain term motive level) : Evaluates context.values term motive := by
  cases formed with
  | lam => exact .lam _
  | synth _ _ _ evaluated => exact evaluated

mutual
  /-- A synthesizing expression computes related values at its synthesized type. -/
  theorem _root_.Tartlet.Semantics.Synthesizes.relatedEvaluation {context : SemanticContext n}
      (typed : Synthesizes context expression term type)
      (comparisons : LocalComparisons (.synth typed))
      {s t leftEnv rightEnv : Environment m n}
      (substitution : RelatedSubstitution .standard context s t leftEnv rightEnv) :
      RelatedEvaluation .standard s t leftEnv rightEnv term type :=
    match typed with
    | .var slot => by exact substitution.var slot
    | .universe level => by exact (RelatedFormation.universe level).evaluation
    | .nat => by exact RelatedFormation.nat.evaluation
    | .atom => by exact RelatedFormation.atom.evaluation
    | .trivial => by exact RelatedFormation.trivialType.evaluation
    | .absurd => by exact RelatedFormation.absurd.evaluation
    | .ann annotation body => by
      have formed := annotation.relatedFormation (comparisons.forChild (.annType (A := annotation) (t := body))) substitution
      have checked := body.relatedEvaluation (comparisons.forChild (.annBody (A := annotation) (t := body))) substitution
        (formed.typeAt substitution annotation.evaluates)
      exact checked.annotation _
    | .pi domain body => by
      have related := domain.relatedFormation (comparisons.forChild (.piDomain (A := domain) (B := body))) substitution
      exact (RelatedFormation.pi substitution domain.evaluates related
        (fun bound => body.relatedFormation (comparisons.forChild (.piCodomain (A := domain) (B := body))) bound)).evaluation
    | .app function argument evaluated applied => by
      exact RelatedEvaluation.application substitution
        (function.relatedEvaluation
        (comparisons.forChild (.appFunction (f := function) (a := argument) (ev := evaluated) (app := applied))) substitution)
        (argument.relatedEvaluation
        (comparisons.forChild (.appArgument (f := function) (a := argument) (ev := evaluated) (app := applied))) substitution) evaluated applied
    | .sigma domain body => by
      have related := domain.relatedFormation (comparisons.forChild (.sigmaDomain (A := domain) (B := body))) substitution
      exact (RelatedFormation.sigma substitution domain.evaluates related
        (fun bound => body.relatedFormation (comparisons.forChild (.sigmaCodomain (A := domain) (B := body))) bound)).evaluation
    | .car pair => by
      exact (pair.relatedEvaluation (comparisons.forChild (.carPair (p := pair))) substitution).first
    | .cdr pair evaluated projected applied => by
      exact RelatedEvaluation.second substitution
        (pair.relatedEvaluation
        (comparisons.forChild (.cdrPair (p := pair) (ev := evaluated) (first := projected) (app := applied))) substitution) evaluated projected applied
    | .eq carrier initial final => by
      have formed := carrier.relatedFormation
        (comparisons.forChild (.eqCarrier (A := carrier) (a := initial) (b := final))) substitution
      have model := formed.typeAt substitution carrier.evaluates
      exact (RelatedFormation.equality substitution carrier.evaluates formed
        (initial.relatedEvaluation (comparisons.forChild (.eqLeft (A := carrier) (a := initial) (b := final))) substitution model)
        (final.relatedEvaluation
        (comparisons.forChild (.eqRight (A := carrier) (a := initial) (b := final))) substitution model)).evaluation
    | .indNat target motive atZero base step evaluated atTarget => by
      exact RelatedEvaluation.induction substitution
        (target.relatedEvaluation (comparisons.forChild
          (.indNatTarget (t := target) (M := motive) (z := atZero) (b := base)
            (s := step) (ev := evaluated) (atTarget := atTarget))) substitution .nat)
        (motive.relatedEvaluation (comparisons.forChild
          (.indNatMotive (t := target) (M := motive) (z := atZero) (b := base)
            (s := step) (ev := evaluated) (atTarget := atTarget))) substitution .nat)
        (base.relatedEvaluation (comparisons.forChild
          (.indNatBase (t := target) (M := motive) (z := atZero) (b := base)
            (s := step) (ev := evaluated) (atTarget := atTarget))) substitution)
        (step.relatedEvaluation (comparisons.forChild
          (.indNatStep (t := target) (M := motive) (z := atZero) (b := base)
            (s := step) (ev := evaluated) (atTarget := atTarget))) substitution)
        evaluated motive.evaluates atZero atTarget
    | .replace proof motive atSource base atTarget => by
      exact RelatedEvaluation.replace substitution
        (proof.relatedEvaluation (comparisons.forChild
          (.replaceProof (p := proof) (M := motive) (start := atSource) (b := base) (finish := atTarget))) substitution)
        (motive.relatedEvaluation (comparisons.forChild
          (.replaceMotive (p := proof) (M := motive) (start := atSource) (b := base) (finish := atTarget))) substitution)
        (base.relatedEvaluation (comparisons.forChild
          (.replaceBase (p := proof) (M := motive) (start := atSource) (b := base) (finish := atTarget))) substitution)
        motive.evaluates atSource atTarget
    | .indAbsurd target result => by
      exact RelatedEvaluation.indAbsurd substitution
        (target.relatedEvaluation (comparisons.forChild (.indAbsurdTarget (p := target) (A := result))) substitution .absurd)
        result.evaluates (result.relatedFormation (comparisons.forChild (.indAbsurdType (p := target) (A := result))) substitution)
  termination_by structural typed

  /-- Checking preserves membership at the supplied interpreted type. -/
  theorem _root_.Tartlet.Semantics.Checks.relatedEvaluation {context : SemanticContext n}
      (typed : Checks context expression type term)
      (comparisons : LocalComparisons (.check typed))
      {s t leftEnv rightEnv : Environment m n}
      (substitution : RelatedSubstitution .standard context s t leftEnv rightEnv)
      (expected : RelatedTypeAt .standard s t type) :
      RelatedEvaluation .standard s t leftEnv rightEnv term type :=
    match typed with
    | .conv synthesis agrees => by
      obtain ⟨_, _, left, right, value⟩ :=
        synthesis.relatedEvaluation (comparisons.forChild (.convTerm (t := synthesis) (eqv := agrees))) substitution
      have compare := comparisons.check (typed := synthesis) (agrees := agrees) .root substitution
      exact ⟨_, _, left, right, value.convert expected compare⟩
    | .lam opened body => by
      exact RelatedEvaluation.lambda substitution expected opened
        (fun bound model => body.relatedEvaluation (comparisons.forChild (.lambdaBody (opened := opened) (t := body))) bound model)
    | .cons first evaluated applied second => by
      exact RelatedEvaluation.pair substitution expected evaluated applied
        (first.relatedEvaluation
        (comparisons.forChild (.pairHead (first := first) (ev := evaluated) (app := applied) (tail := second))) substitution)
        (second.relatedEvaluation
        (comparisons.forChild (.pairTail (first := first) (ev := evaluated) (app := applied) (tail := second))) substitution)
    | .zero => by exact RelatedEvaluation.zero
    | .add1 predecessor => by
      exact (predecessor.relatedEvaluation (comparisons.forChild (.successor (t := predecessor))) substitution .nat).add1
    | .sole => by exact RelatedEvaluation.sole
    | .quote symbol => by exact RelatedEvaluation.quote symbol
    | .same agrees => by
      exact RelatedEvaluation.same expected (comparisons.endpoints (agrees := agrees) .root substitution)
  termination_by structural typed

  theorem _root_.Tartlet.Semantics.FormsType.relatedFormation {context : SemanticContext n}
      (typed : FormsType context expression term type level)
      (comparisons : LocalComparisons (.formation typed))
      {s t leftEnv rightEnv : Environment m n}
      (substitution : RelatedSubstitution .standard context s t leftEnv rightEnv) :
      RelatedFormation .standard leftEnv rightEnv term level :=
    match typed with
    | .type synthesis evaluated => by
      exact (synthesis.relatedEvaluation (comparisons.forChild (.formedType (s := synthesis) (ev := evaluated))) substitution).formation
  termination_by structural typed

  theorem _root_.Tartlet.Semantics.FormsFamily.relatedEvaluation {context : SemanticContext n}
      (typed : FormsFamily context expression domain term motive level)
      (comparisons : LocalComparisons (.motive typed))
      {s t leftEnv rightEnv : Environment m n}
      (substitution : RelatedSubstitution .standard context s t leftEnv rightEnv)
      (expected : RelatedTypeAt .standard s t domain) :
      RelatedEvaluation .standard s t leftEnv rightEnv term (.pi domain (.constant (.universe level))) :=
    match typed with
    | .lam body => by
      exact RelatedEvaluation.lambdaMotive substitution expected
        (fun bound => body.relatedFormation (comparisons.forChild (.lambdaMotiveBody (B := body))) bound)
    | .synth synthesis agrees opened evaluated => by
      exact RelatedEvaluation.synthesizedMotive
        (synthesis.relatedEvaluation
        (comparisons.forChild (.synthMotiveTerm (t := synthesis) (eqv := agrees) (opened := opened) (ev := evaluated))) substitution) expected
        (comparisons.motive (typed := synthesis) (agrees := agrees) (opened := opened) (evaluated := evaluated)
          .root substitution) opened
  termination_by structural typed
end

end Tartlet.Proofs
