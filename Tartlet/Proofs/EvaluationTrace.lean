import Tartlet.Proofs.Evaluation

/-!
# Ordering the calls in an evaluation

A saved closure originates in one lexical context and can be applied
inside another evaluation. Origin proofs can recurse on the actual calls,
including applications and recursive induction beneath eliminators.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

inductive EvaluationTrace where
  | term (run : Evaluates env expression value)
  | application (run : Applies function argument value)
  | projection (run : ProjectsSecond pair value)
  | transport (run : Transports proof motive base level value)
  | induction (run : Inducts target motive base step level value)

inductive EvaluationTrace.Child : EvaluationTrace → EvaluationTrace → Prop where
  | annotation : Child (.term run) (.term (.the A run))
  | piDomain : Child (.term run) (.term (.pi B run))
  | sigmaDomain : Child (.term run) (.term (.sigma B run))
  | appFunction : Child (.term f) (.term (.app f a applied))
  | appArgument : Child (.term a) (.term (.app f a applied))
  | appRun : Child (.application applied) (.term (.app f a applied))
  | pairHead : Child (.term head) (.term (.cons head tail))
  | pairTail : Child (.term tail) (.term (.cons head tail))
  | carPair : Child (.term pair) (.term (.car pair projected))
  | cdrPair : Child (.term pair) (.term (.cdr pair projected))
  | cdrRun : Child (.projection projected) (.term (.cdr pair projected))
  | successor : Child (.term pred) (.term (.add1 pred))
  | equalityCarrier : Child (.term type) (.term (.eq type left right))
  | equalityLeft : Child (.term left) (.term (.eq type left right))
  | equalityRight : Child (.term right) (.term (.eq type left right))
  | transportProof : Child (.term proof) (.term (.replace level proof motive base run))
  | transportMotive : Child (.term motive) (.term (.replace level proof motive base run))
  | transportBase : Child (.term base) (.term (.replace level proof motive base run))
  | transportRun {run : Transports p M b level v} : Child (.transport run) (.term (.replace level proof motive base run))
  | absurdTarget : Child (.term target) (.term (.indAbsurd level target code))
  | absurdCode : Child (.term code) (.term (.indAbsurd level target code))
  | inductionTarget : Child (.term target) (.term (.indNat level target motive base step run))
  | inductionMotive : Child (.term motive) (.term (.indNat level target motive base step run))
  | inductionBase : Child (.term base) (.term (.indNat level target motive base step run))
  | inductionStep : Child (.term step) (.term (.indNat level target motive base step run))
  | inductionRun {run : Inducts t M b s level v} : Child (.induction run) (.term (.indNat level target motive base step run))
  | betaBody : Child (.term body) (.application (.beta body))
  | neutralAppType {run : Applies (.lam C) a B} :
      Child (.application run) (.application (.neutral (domain := A) (function := head) run))
  | neutralCdrType {run : Applies (.lam C) (.neutral A (.car head)) B} :
      Child (.application run) (.projection (.neutral run))
  | neutralTransportSource {first : Applies F a X} {last : Applies F b Y} :
      Child (.application first) (.transport (.neutral (carrier := A) (proof := head) (base := base)
        (level := level) first last))
  | neutralTransportTarget {first : Applies F a X} {last : Applies F b Y} :
      Child (.application last) (.transport (.neutral (carrier := A) (proof := head) (base := base)
        (level := level) first last))
  | initialStep : Child (.application step) (.induction (.add1 step hypothesis apply))
  | inductionHypothesis : Child (.induction hypothesis) (.induction (.add1 step hypothesis apply))
  | stepApplied : Child (.application apply) (.induction (.add1 step hypothesis apply))
  | neutralInductionBase {atZero : Applies F .zero X} {atTarget : Applies F (.neutral .nat head) Y} :
      Child (.application atZero) (.induction (.neutral (base := base) (step := step) (level := level) atZero atTarget))
  | neutralInductionTarget {atZero : Applies F .zero X} {atTarget : Applies F (.neutral .nat head) Y} :
      Child (.application atTarget) (.induction (.neutral (base := base) (step := step) (level := level) atZero atTarget))

private theorem EvaluationTrace.termAcc (run : Evaluates env expression value) :
    Acc Child (.term run) := by
  refine Evaluates.rec
    (motive_1 := fun _ _ _ run => Acc Child (.term run))
    (motive_2 := fun _ _ _ run => Acc Child (.application run))
    (motive_3 := fun _ _ run => Acc Child (.projection run))
    (motive_4 := fun _ _ _ _ _ run => Acc Child (.transport run))
    (motive_5 := fun _ _ _ _ _ _ run => Acc Child (.induction run))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  all_goals
    intros
    constructor
    intro _ edge
    cases edge <;> first
      | assumption
      | grind [Evaluates.deterministic, Applies.deterministic, ProjectsFirst.deterministic, Inducts.deterministic]

private theorem EvaluationTrace.appAcc {f a v : Value n} (run : Applies f a v) :
    Acc Child (.application run) := by
  let env : Environment n 2 := .extend (.extend .empty f) a
  have lhs : Evaluates env (.var 1) f := .var 1
  have rhs : Evaluates env (.var 0) a := .var 0
  exact (termAcc (.app lhs rhs run)).inv (.appRun (f := lhs) (a := rhs) (applied := run))

private theorem EvaluationTrace.cdrAcc {p v : Value n} (run : ProjectsSecond p v) :
    Acc Child (.projection run) := by
  have subject : Evaluates (.extend .empty p : Environment n 1) (.var 0) p := .var 0
  exact (termAcc (.cdr subject run)).inv (.cdrRun (pair := subject) (projected := run))

private theorem EvaluationTrace.transportAcc {p M b v : Value n} (run : Transports p M b level v) :
    Acc Child (.transport run) := by
  let env : Environment n 3 := .extend (.extend (.extend .empty p) M) b
  have proof : Evaluates env (.var 2) p := .var 2
  have motive : Evaluates env (.var 1) M := .var 1
  have base : Evaluates env (.var 0) b := .var 0
  exact (termAcc (.replace level proof motive base run)).inv
    (.transportRun (proof := proof) (motive := motive) (base := base) (run := run))

private theorem EvaluationTrace.inductAcc {t M b s v : Value n} (run : Inducts t M b s level v) :
    Acc Child (.induction run) := by
  let env : Environment n 4 := .extend (.extend (.extend (.extend .empty t) M) b) s
  have target : Evaluates env (.var 3) t := .var 3
  have motive : Evaluates env (.var 2) M := .var 2
  have base : Evaluates env (.var 1) b := .var 1
  have step : Evaluates env (.var 0) s := .var 0
  exact (termAcc (.indNat level target motive base step run)).inv
    (.inductionRun (target := target) (motive := motive) (base := base) (step := step) (run := run))

theorem EvaluationTrace.child_wellFounded : WellFounded Child :=
  ⟨fun trace => match trace with
    | .term run => termAcc run
    | .application run => appAcc run
    | .projection run => cdrAcc run
    | .transport run => transportAcc run
    | .induction run => inductAcc run⟩

abbrev EvaluationTrace.Earlier := Relation.TransGen EvaluationTrace.Child

theorem EvaluationTrace.earlier_wellFounded : WellFounded Earlier :=
  child_wellFounded.transGen

/-- If a call to a closure occurs in the trace, evaluation of the saved
    body with the actual argument occurs strictly before the root. -/
theorem EvaluationTrace.body_earlier {env : Environment n slots} (body : Evaluates (env.extend argument) bodyTerm value)
    (within : EvaluationTrace.Earlier (.application (.beta body)) root) :
    EvaluationTrace.Earlier (.term body) root :=
  (Relation.TransGen.single (EvaluationTrace.Child.betaBody (body := body))).trans within

end Tartlet.Proofs
