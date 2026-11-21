import Tartlet.Proofs.CapturedTyping

/-!
# Following typing origins through evaluation

The induction follows the actual evaluator calls, including the
evaluation of a closure's saved body during β-reduction. This lets
a typing derivation in one lexical context justify an evaluation
under the slots captured in another context.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

structure TermOrigins (context : SemanticContext n) (env : Environment n slots)
    (term : Term slots) (value : Value n) : Prop where
  synthesize : ∀ {type}, SynthesizedInCapture context env term value type → RuntimeOrigin context type value
  check : ∀ {type}, CheckedInCapture context env term value type → RuntimeOrigin context type value

private theorem TermOrigins.ofSynthesis {context : SemanticContext n} {env : Environment n slots}
    (computed : ContextComputation context)
    (shape : ∀ {source : SemanticContext slots} {expression type}, Checks source expression type term →
      ∃ actual, Synthesizes source expression term actual ∧ Conversion.TypesAgree actual type)
    (origin : ∀ {type}, SynthesizedInCapture context env term value type → RuntimeOrigin context type value) :
    TermOrigins context env term value :=
  ⟨origin, fun typing => typing.conversion shape computed origin⟩

private theorem TermOrigins.ofChecking {context : SemanticContext n} {env : Environment n slots}
    (shape : ∀ {source : SemanticContext slots} {expression type}, Synthesizes source expression term type → False)
    (origin : ∀ {type}, CheckedInCapture context env term value type → RuntimeOrigin context type value) :
    TermOrigins context env term value := by
  refine ⟨?_, origin⟩
  intro _ synthesized
  cases synthesized with
  | synthesized _ _ _ typing _ _ _ => exact (shape typing).elim

def EvaluationTrace.termOrigins (context : SemanticContext n) : (trace : EvaluationTrace) → Prop
  | @EvaluationTrace.term k _ env expression value _ =>
    ∀ same : k = n, TermOrigins context (same ▸ env) expression (same ▸ value)
  | _ => True

def EvaluationTrace.EarlierTermOrigins {context : SemanticContext n} (trace : EvaluationTrace) : Prop :=
  ∀ {slots} {env : Environment n slots} {term value} {run : Evaluates env term value},
    EvaluationTrace.Earlier (.term run) trace → TermOrigins context env term value

/-- The remaining evaluator cases can use the origins at every earlier
    term in their trace. In particular the rule for recursive induction
    has access to the bodies of the step functions it calls. -/
structure InductiveEliminationOrigins (context : SemanticContext n) : Prop where
  inductionOfNat : ∀ {slots} {env : Environment n slots}
    {t M b s level} {number motive base step result}
    {targetRun : Evaluates env t number} {motiveRun : Evaluates env M motive}
    {baseRun : Evaluates env b base} {stepRun : Evaluates env s step}
    {induction : Inducts number motive base step level result},
    EvaluationTrace.EarlierTermOrigins (context := context)
      (.term (.indNat level targetRun motiveRun baseRun stepRun induction)) →
    ∀ {type}, SynthesizedInCapture context env (.indNat t M b s level) result type → RuntimeOrigin context type result
  equalityTransport : ∀ {slots} {env : Environment n slots}
    {p M b level} {proof motive base result}
    {proofRun : Evaluates env p proof} {motiveRun : Evaluates env M motive} {baseRun : Evaluates env b base}
    {transport : Transports proof motive base level result},
    EvaluationTrace.EarlierTermOrigins (context := context) (.term (.replace level proofRun motiveRun baseRun transport)) →
    ∀ {type}, SynthesizedInCapture context env (.replace p M b level) result type → RuntimeOrigin context type result

local macro "from_synthesis " computed:ident : tactic =>
  `(tactic| (
    refine TermOrigins.ofSynthesis $computed (fun typing => ?_) ?_
    · cases typing with
      | conv typing eq => exact ⟨_, typing, eq⟩
  ))

local macro "from_checking" : tactic =>
  `(tactic| (
    refine TermOrigins.ofChecking (fun typing => ?_) ?_
    · cases typing
  ))

local macro "synthesized_terminal " tag:term : tactic =>
  `(tactic| (
    intro _ evaluated
    cases evaluated with
    | synthesized _ _ _ typing _ replay _ =>
      cases typing
      cases replay
      exact RuntimeOrigin.terminal $tag
  ))

local macro "checked_terminal " tag:term : tactic =>
  `(tactic| (
    intro _ evaluated
    cases evaluated with
    | checked _ _ _ typing _ _ replay _ =>
      cases typing with
      | conv typing => cases typing
      | _ =>
        cases replay
        exact RuntimeOrigin.terminal $tag
  ))

set_option maxHeartbeats 700000 in
theorem Evaluates.termOrigins_of_inductiveEliminations {context : SemanticContext n} {env : Environment n slots}
    (computed : ContextComputation context) (eliminations : InductiveEliminationOrigins context)
    (run : Evaluates env term value) : TermOrigins context env term value := by
  have all (trace : EvaluationTrace) : trace.termOrigins context := by
    induction trace using EvaluationTrace.earlier_wellFounded.induction with
    | h trace earlier =>
      cases trace with
      | term run =>
        intro same
        cases same
        have below : EvaluationTrace.EarlierTermOrigins (context := context) (.term run) :=
          fun {slots env term value run} path => earlier (.term run) path rfl
        cases run with
        | var slot =>
          from_synthesis computed
          exact fun evaluated => evaluated.variable
        | the annotation body =>
          from_synthesis computed
          exact fun evaluated => (below (.single (.annotation (A := annotation) (run := body)))).check
            (evaluated.annotationBody body)
        | lam body =>
          from_checking
          exact fun evaluated => evaluated.lambda
        | pi codomain domain =>
          from_synthesis computed
          exact fun evaluated => evaluated.piCode domain
            (below (.single (.piDomain (B := codomain) (run := domain)))).synthesize
        | sigma codomain domain =>
          from_synthesis computed
          exact fun evaluated => evaluated.sigmaCode domain
            (below (.single (.sigmaDomain (B := codomain) (run := domain)))).synthesize
        | app function argument application =>
          from_synthesis computed
          exact fun evaluated => evaluated.application function argument application computed
            (below (.single (.appFunction (f := function) (a := argument) (applied := application)))).synthesize
            (below (.single (.appArgument (f := function) (a := argument) (applied := application)))).check
            (fun edge => (below (.tail (.single edge) (.appRun (f := function)
              (a := argument) (applied := application)))).check)
        | cons head tail =>
          from_checking
          exact fun evaluated => evaluated.pair head tail computed
            (below (.single (.pairHead (head := head) (tail := tail)))).check
            (below (.single (.pairTail (head := head) (tail := tail)))).check
        | car pair projected =>
          from_synthesis computed
          exact fun evaluated => evaluated.firstProjection pair projected computed
            (below (.single (.carPair (pair := pair) (projected := projected)))).synthesize
        | cdr pair projected =>
          from_synthesis computed
          exact fun evaluated => evaluated.secondProjection pair projected computed
            (below (.single (.cdrPair (pair := pair) (projected := projected)))).synthesize
        | «universe» level =>
          from_synthesis computed
          synthesized_terminal (.universe level)
        | nat =>
          from_synthesis computed
          synthesized_terminal .nat
        | atom =>
          from_synthesis computed
          synthesized_terminal .atom
        | trivial =>
          from_synthesis computed
          synthesized_terminal .trivial
        | absurd =>
          from_synthesis computed
          synthesized_terminal .absurd
        | zero =>
          from_checking
          checked_terminal .zero
        | add1 predecessor =>
          from_checking
          exact fun evaluated => evaluated.successor predecessor
            (below (.single (.successor (pred := predecessor)))).check
        | sole =>
          from_checking
          checked_terminal .sole
        | quote symbol =>
          from_checking
          checked_terminal (.quote symbol)
        | eq carrier left right =>
          from_synthesis computed
          exact fun evaluated => evaluated.equalityCode carrier left right
            (below (.single (.equalityCarrier (type := carrier) (left := left) (right := right)))).synthesize
            (below (.single (.equalityLeft (type := carrier) (left := left) (right := right)))).check
            (below (.single (.equalityRight (type := carrier) (left := left) (right := right)))).check
        | same =>
          from_checking
          exact fun evaluated => evaluated.reflexivity
        | indAbsurd level target code =>
          from_synthesis computed
          exact fun evaluated => evaluated.absurdElimination target code
            (below (.single (.absurdTarget (level := level) (target := target) (code := code)))).check
            (below (.single (.absurdCode (level := level) (target := target) (code := code)))).synthesize
        | indNat _ target motive base step induction =>
          from_synthesis computed
          exact fun evaluated => eliminations.inductionOfNat (targetRun := target) (motiveRun := motive)
            (baseRun := base) (stepRun := step) (induction := induction) below evaluated
        | replace _ proof motive base transport =>
          from_synthesis computed
          exact fun evaluated => eliminations.equalityTransport (proofRun := proof) (motiveRun := motive)
            (baseRun := base) (transport := transport) below evaluated
      | _ => exact True.intro
  exact all (.term run) rfl

end Tartlet.Proofs
