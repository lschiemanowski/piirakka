import Tartlet.Proofs.EvaluationTrace

/-!
# Reflecting evaluation along ambient renaming

A run whose input values come from a smaller ambient scope can be
replayed in that scope. Closures retain all their lexical slots and
their original term. The result maps to the given result under the
same renaming.
-/

namespace Tartlet.Semantics

theorem ProjectsFirst.beforeRename {pair : Value n} (ρ : Renaming n m)
    (run : ProjectsFirst (pair.rename ρ) result) :
    ∃ original, ProjectsFirst pair original ∧ original.rename ρ = result := by
  cases pair <;> simp only [Value.rename] at run
  case pair => cases run; exact ⟨_, .pair, rfl⟩
  case neutral type head =>
    cases type <;> simp only [Value.rename] at run <;> cases run
    exact ⟨_, .neutral, rfl⟩
  all_goals cases run

open Tartlet.Proofs

private def ReflectsRename : EvaluationTrace → Prop
  | @EvaluationTrace.term m slots renamed term result _ =>
    ∀ {n} (ρ : Renaming n m) (env : Environment n slots), env.rename ρ = renamed →
      ∃ original, Evaluates env term original ∧ original.rename ρ = result
  | @EvaluationTrace.application m f a result _ =>
    ∀ {n} (ρ : Renaming n m) (function argument : Value n),
      function.rename ρ = f → argument.rename ρ = a →
      ∃ original, Applies function argument original ∧ original.rename ρ = result
  | @EvaluationTrace.projection m p result _ =>
    ∀ {n} (ρ : Renaming n m) (pair : Value n), pair.rename ρ = p →
      ∃ original, ProjectsSecond pair original ∧ original.rename ρ = result
  | @EvaluationTrace.transport m p M b level result _ =>
    ∀ {n} (ρ : Renaming n m) (proof motive base : Value n),
      proof.rename ρ = p → motive.rename ρ = M → base.rename ρ = b →
      ∃ original, Transports proof motive base level original ∧ original.rename ρ = result
  | @EvaluationTrace.induction m t M b s level result _ =>
    ∀ {n} (ρ : Renaming n m) (target motive base step : Value n),
      target.rename ρ = t → motive.rename ρ = M → base.rename ρ = b → step.rename ρ = s →
      ∃ original, Inducts target motive base step level original ∧ original.rename ρ = result

private theorem reflectsEvaluationRename (trace : EvaluationTrace) : ReflectsRename trace := by
  induction trace using EvaluationTrace.child_wellFounded.induction with
  | h trace prior =>
    cases trace with
    | term run =>
      intro _ ρ env same
      cases run with
      | var slot =>
        cases same
        exact ⟨_, .var slot, (Environment.lookup_rename _ _ _).symm⟩
      | the annotation body =>
        obtain ⟨_, lowered, rfl⟩ := (prior (.term body) (.annotation (A := annotation) (run := body))) ρ env same
        exact ⟨_, .the annotation lowered, rfl⟩
      | lam body =>
        cases same
        exact ⟨_, .lam body, rfl⟩
      | pi body domain =>
        obtain ⟨_, lowered, rfl⟩ := (prior (.term domain) (.piDomain (B := body) (run := domain))) ρ env same
        cases same
        exact ⟨_, .pi body lowered, rfl⟩
      | sigma body domain =>
        obtain ⟨_, lowered, rfl⟩ := (prior (.term domain) (.sigmaDomain (B := body) (run := domain))) ρ env same
        cases same
        exact ⟨_, .sigma body lowered, rfl⟩
      | app fn argument applied =>
        obtain ⟨_, fnRun, rfl⟩ := (prior (.term fn) (.appFunction (f := fn) (a := argument) (applied := applied))) ρ env same
        obtain ⟨_, argRun, rfl⟩ := (prior (.term argument) (.appArgument (f := fn) (a := argument) (applied := applied))) ρ env same
        obtain ⟨_, bodyRun, rfl⟩ := (prior (.application applied) (.appRun (f := fn) (a := argument) (applied := applied))) ρ _ _ rfl rfl
        exact ⟨_, .app fnRun argRun bodyRun, rfl⟩
      | cons first last =>
        obtain ⟨_, left, rfl⟩ := (prior (.term first) (.pairHead (head := first) (tail := last))) ρ env same
        obtain ⟨_, right, rfl⟩ := (prior (.term last) (.pairTail (head := first) (tail := last))) ρ env same
        exact ⟨_, .cons left right, rfl⟩
      | car pair projected =>
        obtain ⟨_, source, rfl⟩ := (prior (.term pair) (.carPair (pair := pair) (projected := projected))) ρ env same
        obtain ⟨_, first, rfl⟩ := ProjectsFirst.beforeRename ρ projected
        exact ⟨_, .car source first, rfl⟩
      | cdr pair projected =>
        obtain ⟨_, source, rfl⟩ := (prior (.term pair) (.cdrPair (pair := pair) (projected := projected))) ρ env same
        obtain ⟨_, last, rfl⟩ := (prior (.projection projected) (.cdrRun (pair := pair) (projected := projected))) ρ _ rfl
        exact ⟨_, .cdr source last, rfl⟩
      | «universe» level => exact ⟨_, .universe level, rfl⟩
      | nat => exact ⟨_, .nat, rfl⟩
      | atom => exact ⟨_, .atom, rfl⟩
      | trivial => exact ⟨_, .trivial, rfl⟩
      | absurd => exact ⟨_, .absurd, rfl⟩
      | zero => exact ⟨_, .zero, rfl⟩
      | add1 predecessor =>
        obtain ⟨_, pred, rfl⟩ := (prior (.term predecessor) (.successor (pred := predecessor))) ρ env same
        exact ⟨_, .add1 pred, rfl⟩
      | sole => exact ⟨_, .sole, rfl⟩
      | quote symbol => exact ⟨_, .quote symbol, rfl⟩
      | eq carrier first last =>
        obtain ⟨_, type, rfl⟩ := (prior (.term carrier) (.equalityCarrier (type := carrier) (left := first) (right := last))) ρ env same
        obtain ⟨_, left, rfl⟩ := (prior (.term first) (.equalityLeft (type := carrier) (left := first) (right := last))) ρ env same
        obtain ⟨_, right, rfl⟩ := (prior (.term last) (.equalityRight (type := carrier) (left := first) (right := last))) ρ env same
        exact ⟨_, .eq type left right, rfl⟩
      | same => exact ⟨_, .same, rfl⟩
      | replace level proof motive base transported =>
        obtain ⟨_, proofRun, rfl⟩ := (prior (.term proof) (.transportProof (proof := proof) (motive := motive) (base := base) (run := transported))) ρ env same
        obtain ⟨_, motiveRun, rfl⟩ := (prior (.term motive) (.transportMotive (proof := proof) (motive := motive) (base := base) (run := transported))) ρ env same
        obtain ⟨_, baseRun, rfl⟩ := (prior (.term base) (.transportBase (proof := proof) (motive := motive) (base := base) (run := transported))) ρ env same
        obtain ⟨_, lowered, rfl⟩ := (prior (.transport transported) (.transportRun (proof := proof) (motive := motive) (base := base) (run := transported))) ρ _ _ _ rfl rfl rfl
        exact ⟨_, .replace level proofRun motiveRun baseRun lowered, rfl⟩
      | indAbsurd level target code =>
        obtain ⟨source, targetRun, targetEq⟩ := (prior (.term target) (.absurdTarget (level := level) (target := target) (code := code))) ρ env same
        obtain ⟨_, codeRun, rfl⟩ := (prior (.term code) (.absurdCode (level := level) (target := target) (code := code))) ρ env same
        cases source <;> simp [Value.rename] at targetEq
        rename_i type head
        cases type <;> simp [Value.rename] at targetEq
        obtain ⟨_, rfl⟩ := targetEq
        exact ⟨_, .indAbsurd level targetRun codeRun, rfl⟩
      | indNat level target motive base step inducted =>
        obtain ⟨_, targetRun, rfl⟩ := (prior (.term target) (.inductionTarget (level := level) (target := target) (motive := motive) (base := base) (step := step) (run := inducted))) ρ env same
        obtain ⟨_, motiveRun, rfl⟩ := (prior (.term motive) (.inductionMotive (level := level) (target := target) (motive := motive) (base := base) (step := step) (run := inducted))) ρ env same
        obtain ⟨_, baseRun, rfl⟩ := (prior (.term base) (.inductionBase (level := level) (target := target) (motive := motive) (base := base) (step := step) (run := inducted))) ρ env same
        obtain ⟨_, stepRun, rfl⟩ := (prior (.term step) (.inductionStep (level := level) (target := target) (motive := motive) (base := base) (step := step) (run := inducted))) ρ env same
        obtain ⟨_, lowered, rfl⟩ := (prior (.induction inducted) (.inductionRun (target := target) (motive := motive) (base := base) (step := step) (run := inducted))) ρ _ _ _ _ rfl rfl rfl rfl
        exact ⟨_, .indNat level targetRun motiveRun baseRun stepRun lowered, rfl⟩

    | application run =>
      intro _ ρ function argument fnEq argEq
      cases run with
      | beta bodyRun =>
        cases function <;> simp [Value.rename] at fnEq
        rename_i closure
        cases closure with
        | «syntax» saved body =>
          simp only [Closure.rename, Closure.syntax.injEq] at fnEq
          obtain ⟨rfl, same, rfl⟩ := fnEq
          cases eq_of_heq same
          cases argEq
          obtain ⟨_, original, rfl⟩ := (prior (.term bodyRun) (.betaBody (body := bodyRun))) ρ (saved.extend argument) rfl
          exact ⟨_, .beta original, rfl⟩
      | neutral app =>
        cases function <;> simp [Value.rename] at fnEq
        rename_i type head
        cases type <;> simp [Value.rename] at fnEq
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := fnEq
        cases argEq
        obtain ⟨_, original, rfl⟩ := (prior (.application app) (.neutralAppType (run := app))) ρ (.lam _) argument rfl rfl
        exact ⟨_, .neutral original, rfl⟩

    | projection run =>
      intro _ ρ pair same
      cases run with
      | pair =>
        cases pair <;> simp [Value.rename] at same
        exact ⟨_, .pair, by simp_all⟩
      | neutral applied =>
        cases pair <;> simp [Value.rename] at same
        rename_i type head
        cases type <;> simp [Value.rename] at same
        rename_i domain codomain
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := same
        obtain ⟨_, original, rfl⟩ := (prior (.application applied) (.neutralCdrType (run := applied))) ρ (.lam codomain) (.neutral domain (.car head)) rfl rfl
        exact ⟨_, .neutral original, rfl⟩

    | transport run =>
      intro _ ρ proof motive base proofEq motiveEq baseEq
      cases run with
      | same =>
        cases proof <;> simp [Value.rename] at proofEq
        exact ⟨_, .same, baseEq⟩
      | neutral first last =>
        cases proof <;> simp [Value.rename] at proofEq
        rename_i type head
        cases type <;> simp [Value.rename] at proofEq
        rename_i type left right
        obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := proofEq
        cases motiveEq
        cases baseEq
        obtain ⟨_, firstRun, rfl⟩ := (prior (.application first) (.neutralTransportSource (first := first) (last := last))) ρ motive left rfl rfl
        obtain ⟨_, lastRun, rfl⟩ := (prior (.application last) (.neutralTransportTarget (first := first) (last := last))) ρ motive right rfl rfl
        exact ⟨_, .neutral firstRun lastRun, rfl⟩

    | induction run =>
      intro _ ρ target motive base step targetEq motiveEq baseEq stepEq
      cases run with
      | zero =>
        cases target <;> simp [Value.rename] at targetEq
        exact ⟨_, .zero, baseEq⟩
      | add1 initial hypothesis application =>
        cases target <;> simp [Value.rename] at targetEq
        rename_i predecessor
        cases targetEq
        cases motiveEq
        cases baseEq
        cases stepEq
        obtain ⟨_, initialRun, rfl⟩ := (prior (.application initial) (.initialStep (step := initial) (hypothesis := hypothesis) (apply := application))) ρ step predecessor rfl rfl
        obtain ⟨_, previous, rfl⟩ := (prior (.induction hypothesis) (.inductionHypothesis (step := initial) (hypothesis := hypothesis) (apply := application))) ρ predecessor motive base step rfl rfl rfl rfl
        obtain ⟨_, last, rfl⟩ := (prior (.application application) (.stepApplied (step := initial) (hypothesis := hypothesis) (apply := application))) ρ _ _ rfl rfl
        exact ⟨_, .add1 initialRun previous last, rfl⟩
      | neutral first last =>
        cases target <;> simp [Value.rename] at targetEq
        rename_i type head
        cases type <;> simp [Value.rename] at targetEq
        obtain ⟨_, rfl⟩ := targetEq
        cases motiveEq
        cases baseEq
        cases stepEq
        obtain ⟨_, firstRun, rfl⟩ := (prior (.application first) (.neutralInductionBase (atZero := first) (atTarget := last))) ρ motive .zero rfl rfl
        obtain ⟨_, lastRun, rfl⟩ := (prior (.application last) (.neutralInductionTarget (atZero := first) (atTarget := last))) ρ motive (.neutral .nat head) rfl rfl
        exact ⟨_, .neutral firstRun lastRun, rfl⟩

theorem Evaluates.beforeRename {renamedEnv : Environment m slots} {term : Term slots}
      (run : Evaluates renamedEnv term result) (ρ : Renaming n m)
      (env : Environment n slots) (same : env.rename ρ = renamedEnv) :
      ∃ original, Evaluates env term original ∧ original.rename ρ = result :=
  reflectsEvaluationRename (.term run) ρ env same

theorem Applies.beforeRename {f arg : Value m}
      (run : Applies f arg result) (ρ : Renaming n m)
      (function argument : Value n) (fnEq : function.rename ρ = f) (argEq : argument.rename ρ = arg) :
      ∃ original, Applies function argument original ∧ original.rename ρ = result :=
  reflectsEvaluationRename (.application run) ρ function argument fnEq argEq

theorem ProjectsSecond.beforeRename {p : Value m}
      (run : ProjectsSecond p result) (ρ : Renaming n m) (pair : Value n) (same : pair.rename ρ = p) :
      ∃ original, ProjectsSecond pair original ∧ original.rename ρ = result :=
  reflectsEvaluationRename (.projection run) ρ pair same

theorem Transports.beforeRename {p M b : Value m}
      (run : Transports p M b level result) (ρ : Renaming n m)
      (proof motive base : Value n) (proofEq : proof.rename ρ = p) (motiveEq : motive.rename ρ = M)
      (baseEq : base.rename ρ = b) :
      ∃ original, Transports proof motive base level original ∧ original.rename ρ = result :=
  reflectsEvaluationRename (.transport run) ρ proof motive base proofEq motiveEq baseEq

theorem Inducts.beforeRename {t M b s : Value m}
      (run : Inducts t M b s level result) (ρ : Renaming n m)
      (target motive base step : Value n) (targetEq : target.rename ρ = t) (motiveEq : motive.rename ρ = M)
      (baseEq : base.rename ρ = b) (stepEq : step.rename ρ = s) :
      ∃ original, Inducts target motive base step level original ∧ original.rename ρ = result :=
  reflectsEvaluationRename (.induction run) ρ target motive base step targetEq motiveEq baseEq stepEq

end Tartlet.Semantics
