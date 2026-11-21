import Tartlet.Proofs.Evaluation

/-!
# Substituting for ambient neutrals

A semantic substitution supplies a value for each ambient variable. It
updates the values captured by closures and resumes blocked computations.
A closure's lexical term and the order of its saved slots are preserved.
-/

namespace Tartlet.Semantics

mutual
  inductive Value.Reevaluates {n k : Nat} (substitution : Environment k n) :
      Value n → Value k → Prop where
    | universe : Value.Reevaluates substitution (.universe level) (.universe level)
    | pi : Value.Reevaluates substitution domain domain' →
        Closure.Reevaluates substitution codomain codomain' →
        Value.Reevaluates substitution (.pi domain codomain) (.pi domain' codomain')
    | lam : Closure.Reevaluates substitution body body' →
        Value.Reevaluates substitution (.lam body) (.lam body')
    | sigma : Value.Reevaluates substitution domain domain' →
        Closure.Reevaluates substitution codomain codomain' →
        Value.Reevaluates substitution (.sigma domain codomain) (.sigma domain' codomain')
    | pair : Value.Reevaluates substitution first first' → Value.Reevaluates substitution second second' →
        Value.Reevaluates substitution (.pair first second) (.pair first' second')
    | nat : Value.Reevaluates substitution .nat .nat
    | zero : Value.Reevaluates substitution .zero .zero
    | add1 : Value.Reevaluates substitution predecessor predecessor' →
        Value.Reevaluates substitution (.add1 predecessor) (.add1 predecessor')
    | eq : Value.Reevaluates substitution carrier carrier' →
        Value.Reevaluates substitution left left' → Value.Reevaluates substitution right right' →
        Value.Reevaluates substitution (.eq carrier left right) (.eq carrier' left' right')
    | same : Value.Reevaluates substitution .same .same
    | trivial : Value.Reevaluates substitution .trivial .trivial
    | sole : Value.Reevaluates substitution .sole .sole
    | absurd : Value.Reevaluates substitution .absurd .absurd
    | atom : Value.Reevaluates substitution .atom .atom
    | quote : Value.Reevaluates substitution (.quote symbol) (.quote symbol)
    | neutral : Neutral.Resumes substitution computation result →
        Value.Reevaluates substitution (.neutral stored computation) result

  inductive Closure.Reevaluates {n k : Nat} (substitution : Environment k n) :
      Closure n → Closure k → Prop where
    | syntax : Environment.Reevaluates substitution saved saved' →
        Closure.Reevaluates substitution (.syntax saved body) (.syntax saved' body)

  inductive Environment.Reevaluates {n k : Nat} (substitution : Environment k n) :
      {slots : Nat} → Environment n slots → Environment k slots → Prop where
    | empty : Environment.Reevaluates substitution .empty .empty
    | extend : Environment.Reevaluates substitution prior prior' → Value.Reevaluates substitution value value' →
        Environment.Reevaluates substitution (.extend prior value) (.extend prior' value')

  /-- The resumed operation uses the types of the substituted operands.
      The original spine's type annotations supply data for read-back. -/
  inductive Neutral.Resumes {n k : Nat} (substitution : Environment k n) :
      Neutral n → Value k → Prop where
    | var (slot : Fin n) : Neutral.Resumes substitution (.var slot) (substitution.lookup slot)
    | app : Neutral.Resumes substitution function function' →
        Value.Reevaluates substitution argument.value argument' →
        Applies function' argument' result →
        Neutral.Resumes substitution (.app function argument) result
    | car : Neutral.Resumes substitution pair pair' → ProjectsFirst pair' result →
        Neutral.Resumes substitution (.car pair) result
    | cdr : Neutral.Resumes substitution pair pair' → ProjectsSecond pair' result →
        Neutral.Resumes substitution (.cdr pair) result
    | indNat : Neutral.Resumes substitution target target' →
        Value.Reevaluates substitution motive.value motive' →
        Value.Reevaluates substitution base.value base' →
        Value.Reevaluates substitution step.value step' →
        Inducts target' motive' base' step' level result →
        Neutral.Resumes substitution (.indNat target motive base step level) result
    | replace : Neutral.Resumes substitution proof proof' →
        Value.Reevaluates substitution motive.value motive' →
        Value.Reevaluates substitution base.value base' →
        Transports proof' motive' base' level result →
        Neutral.Resumes substitution (.replace proof motive base level) result
    | indAbsurd : Neutral.Resumes substitution target (.neutral .absurd target') →
        Value.Reevaluates substitution type.value type' →
        Neutral.Resumes substitution (.indAbsurd target type level)
          (.neutral type' (.indAbsurd target' ⟨.universe level, type'⟩ level))
end

theorem Environment.Reevaluates.lookup {env : Environment n slots} {env' : Environment k slots}
    (reevaluated : Environment.Reevaluates substitution env env') (slot : Fin slots) :
    Value.Reevaluates substitution (env.lookup slot) (env'.lookup slot) := by
  induction slots with
  | zero => exact Fin.elim0 slot
  | succ slots ih =>
    cases reevaluated with
    | extend prior value => exact Fin.cases value (fun index => ih prior index) slot

theorem ProjectsFirst.reevaluates {pair : Value n}
    (original : ProjectsFirst pair result) (revised : ProjectsFirst pair' result')
    (pairReevaluates : Value.Reevaluates substitution pair pair') :
    Value.Reevaluates substitution result result' := by
  cases original with
  | pair =>
    cases pairReevaluates with
    | pair first _ =>
      cases revised
      exact first
  | neutral =>
    cases pairReevaluates with
    | neutral resumed => exact .neutral (.car resumed revised)

mutual
  /-- Evaluating a lexical term in two related environments gives related
      results whenever both evaluations exist. -/
  theorem Evaluates.reevaluates {env : Environment n slots} (original : Evaluates env term result)
      (revised : Evaluates env' term result') (environments : Environment.Reevaluates substitution env env') :
      Value.Reevaluates substitution result result' :=
    match original with
    | .var slot => by cases revised; exact environments.lookup slot
    | .the _ body => by cases revised with | the _ other => exact body.reevaluates other environments
    | .lam _ => by cases revised; exact .lam (.syntax environments)
    | .pi _ domain => by
      cases revised with
      | pi _ other => exact .pi (domain.reevaluates other environments) (.syntax environments)
    | .sigma _ domain => by
      cases revised with
      | sigma _ other => exact .sigma (domain.reevaluates other environments) (.syntax environments)
    | .app function argument applied => by
      cases revised with
      | app otherFunction otherArgument otherApplied =>
        exact applied.reevaluates otherApplied (function.reevaluates otherFunction environments)
          (argument.reevaluates otherArgument environments)
    | .cons first second => by
      cases revised with
      | cons otherFirst otherSecond =>
        exact .pair (first.reevaluates otherFirst environments) (second.reevaluates otherSecond environments)
    | .car pair first => by
      cases revised with
      | car otherPair otherFirst => exact first.reevaluates otherFirst (pair.reevaluates otherPair environments)
    | .cdr pair second => by
      cases revised with
      | cdr otherPair otherSecond => exact second.reevaluates otherSecond (pair.reevaluates otherPair environments)
    | .universe _ => by cases revised; exact .universe
    | .nat => by cases revised; exact .nat
    | .atom => by cases revised; exact .atom
    | .trivial => by cases revised; exact .trivial
    | .absurd => by cases revised; exact .absurd
    | .zero => by cases revised; exact .zero
    | .add1 predecessor => by
      cases revised with
      | add1 other => exact .add1 (predecessor.reevaluates other environments)
    | .sole => by cases revised; exact .sole
    | .quote _ => by cases revised; exact .quote
    | .eq carrier left right => by
      cases revised with
      | eq otherCarrier otherLeft otherRight =>
        exact .eq (carrier.reevaluates otherCarrier environments) (left.reevaluates otherLeft environments)
          (right.reevaluates otherRight environments)
    | .same => by cases revised; exact .same
    | .replace _ proof motive base transported => by
      cases revised with
      | replace _ otherProof otherMotive otherBase otherTransported =>
        exact transported.reevaluates otherTransported (proof.reevaluates otherProof environments)
          (motive.reevaluates otherMotive environments) (base.reevaluates otherBase environments)
    | .indAbsurd _ target type => by
      cases revised with
      | indAbsurd _ otherTarget otherType =>
        have targetReevaluates := target.reevaluates otherTarget environments
        cases targetReevaluates with
        | neutral resumed => exact .neutral (.indAbsurd resumed (type.reevaluates otherType environments))
    | .indNat _ target motive base step inducted => by
      cases revised with
      | indNat _ otherTarget otherMotive otherBase otherStep otherInducted =>
        exact inducted.reevaluates otherInducted (target.reevaluates otherTarget environments)
          (motive.reevaluates otherMotive environments) (base.reevaluates otherBase environments)
          (step.reevaluates otherStep environments)
  termination_by structural original

  theorem Applies.reevaluates {function : Value n} (original : Applies function argument result)
      (revised : Applies function' argument' result')
      (functions : Value.Reevaluates substitution function function')
      (arguments : Value.Reevaluates substitution argument argument') :
      Value.Reevaluates substitution result result' :=
    match original with
    | .beta body => by
      cases functions with
      | lam closure =>
        cases closure with
        | «syntax» saved =>
          cases revised with
          | beta other => exact body.reevaluates other (.extend saved arguments)
    | .neutral _ => by
      cases functions with
      | neutral resumed => exact .neutral (.app resumed arguments revised)
  termination_by structural original

  theorem ProjectsSecond.reevaluates {pair : Value n} (original : ProjectsSecond pair result)
      (revised : ProjectsSecond pair' result') (pairs : Value.Reevaluates substitution pair pair') :
      Value.Reevaluates substitution result result' :=
    match original with
    | .pair => by
      cases pairs with
      | pair _ second => cases revised; exact second
    | .neutral _ => by
      cases pairs with
      | neutral resumed => exact .neutral (.cdr resumed revised)

  theorem Transports.reevaluates {proof : Value n} (original : Transports proof motive base level result)
      (revised : Transports proof' motive' base' level result')
      (proofs : Value.Reevaluates substitution proof proof')
      (motives : Value.Reevaluates substitution motive motive')
      (bases : Value.Reevaluates substitution base base') :
      Value.Reevaluates substitution result result' :=
    match original with
    | .same => by cases proofs; cases revised; exact bases
    | .neutral _ _ => by
      cases proofs with
      | neutral resumed => exact .neutral (.replace resumed motives bases revised)

  theorem Inducts.reevaluates {target : Value n} (original : Inducts target motive base step level result)
      (revised : Inducts target' motive' base' step' level result')
      (targets : Value.Reevaluates substitution target target')
      (motives : Value.Reevaluates substitution motive motive')
      (bases : Value.Reevaluates substitution base base')
      (steps : Value.Reevaluates substitution step step') :
      Value.Reevaluates substitution result result' :=
    match original with
    | .zero => by cases targets; cases revised; exact bases
    | .add1 atPredecessor hypothesis atHypothesis => by
      cases targets with
      | add1 predecessors =>
        cases revised with
        | add1 otherPredecessor otherHypothesis otherApplied =>
          exact atHypothesis.reevaluates otherApplied (atPredecessor.reevaluates otherPredecessor steps predecessors)
            (hypothesis.reevaluates otherHypothesis predecessors motives bases steps)
    | .neutral _ _ => by
      cases targets with
      | neutral resumed => exact .neutral (.indNat resumed motives bases steps revised)
  termination_by structural original
end

mutual
  theorem Value.Reevaluates.deterministic {source : Value n}
      (first : Value.Reevaluates substitution source left) (second : Value.Reevaluates substitution source right) :
      left = right :=
    match first with
    | .universe => by cases second; rfl
    | .nat => by cases second; rfl
    | .zero => by cases second; rfl
    | .same => by cases second; rfl
    | .trivial => by cases second; rfl
    | .sole => by cases second; rfl
    | .absurd => by cases second; rfl
    | .atom => by cases second; rfl
    | .quote => by cases second; rfl
    | .pi domain codomain => by
      cases second with
      | pi otherDomain otherCodomain => rw [domain.deterministic otherDomain, codomain.deterministic otherCodomain]
    | .lam body => by cases second with | lam other => rw [body.deterministic other]
    | .sigma domain codomain => by
      cases second with
      | sigma otherDomain otherCodomain => rw [domain.deterministic otherDomain, codomain.deterministic otherCodomain]
    | .pair first secondComponent => by
      cases second with
      | pair otherFirst otherSecond => rw [first.deterministic otherFirst, secondComponent.deterministic otherSecond]
    | .add1 predecessor => by cases second with | add1 other => rw [predecessor.deterministic other]
    | .eq carrier initial final => by
      cases second with
      | eq otherCarrier otherInitial otherFinal =>
        rw [carrier.deterministic otherCarrier, initial.deterministic otherInitial, final.deterministic otherFinal]
    | .neutral resumed => by cases second with | neutral other => exact resumed.deterministic other
  termination_by structural first

  theorem Closure.Reevaluates.deterministic {source : Closure n}
      (first : Closure.Reevaluates substitution source left) (second : Closure.Reevaluates substitution source right) :
      left = right :=
    match first with
    | .syntax environment => by cases second with | «syntax» other => rw [environment.deterministic other]
  termination_by structural first

  theorem Environment.Reevaluates.deterministic {source : Environment n slots}
      {left : Environment k slots} {substitution : Environment k n}
      (first : Environment.Reevaluates substitution source left) :
      ∀ {right : Environment k slots}, Environment.Reevaluates substitution source right → left = right :=
    match slots, source, left, first with
    | _, _, _, .empty => by intro second; cases second; rfl
    | _, _, _, .extend prior value => by
      intro second
      cases second with
      | extend otherPrior otherValue => rw [prior.deterministic otherPrior, value.deterministic otherValue]
  termination_by structural first

  theorem Neutral.Resumes.deterministic {source : Neutral n}
      (first : Neutral.Resumes substitution source left) (second : Neutral.Resumes substitution source right) :
      left = right :=
    match first with
    | .var _ => by cases second; rfl
    | .app function argument applied => by
      cases second with
      | app otherFunction otherArgument otherApplied =>
        cases function.deterministic otherFunction
        cases argument.deterministic otherArgument
        exact applied.deterministic otherApplied
    | .car pair projected => by
      cases second with
      | car otherPair otherProjected =>
        cases pair.deterministic otherPair
        exact projected.deterministic otherProjected
    | .cdr pair projected => by
      cases second with
      | cdr otherPair otherProjected =>
        cases pair.deterministic otherPair
        exact projected.deterministic otherProjected
    | .indNat target motive base step inducts => by
      cases second with
      | indNat otherTarget otherMotive otherBase otherStep otherInducts =>
        cases target.deterministic otherTarget
        cases motive.deterministic otherMotive
        cases base.deterministic otherBase
        cases step.deterministic otherStep
        exact inducts.deterministic otherInducts
    | .replace proof motive base transported => by
      cases second with
      | replace otherProof otherMotive otherBase otherTransported =>
        cases proof.deterministic otherProof
        cases motive.deterministic otherMotive
        cases base.deterministic otherBase
        exact transported.deterministic otherTransported
    | .indAbsurd target type => by
      cases second with
      | indAbsurd otherTarget otherType =>
        have sameTarget := (Value.neutral.inj (target.deterministic otherTarget)).2
        rw [sameTarget, type.deterministic otherType]
  termination_by structural first
end

mutual
  /-- Rename the source and target of a semantic substitution. The new
      assignment must give the renamed value at each renamed slot. -/
  theorem Value.Reevaluates.reindex {source : Value n} {value : Value k}
      {σ : Environment k n} {σ' : Environment k' n'} (replay : Value.Reevaluates σ source value) (ρ : Renaming n n') (τ : Renaming k k')
      (slots : ∀ slot, (σ' : Environment k' n').lookup (ρ slot) =
        ((σ : Environment k n).lookup slot).rename τ) :
      Value.Reevaluates σ' (source.rename ρ) (value.rename τ) :=
    match replay with
    | .universe => .universe
    | .pi domain codomain => .pi (domain.reindex ρ τ slots) (codomain.reindex ρ τ slots)
    | .lam body => .lam (body.reindex ρ τ slots)
    | .sigma domain codomain => .sigma (domain.reindex ρ τ slots) (codomain.reindex ρ τ slots)
    | .pair first second => .pair (first.reindex ρ τ slots) (second.reindex ρ τ slots)
    | .nat => .nat
    | .zero => .zero
    | .add1 predecessor => .add1 (predecessor.reindex ρ τ slots)
    | .eq carrier initial final =>
      .eq (carrier.reindex ρ τ slots) (initial.reindex ρ τ slots) (final.reindex ρ τ slots)
    | .same => .same
    | .trivial => .trivial
    | .sole => .sole
    | .absurd => .absurd
    | .atom => .atom
    | .quote => .quote
    | .neutral resumed => .neutral (resumed.reindex ρ τ slots)
  termination_by structural replay

  theorem Closure.Reevaluates.reindex {source : Closure n} {value : Closure k}
      {σ : Environment k n} {σ' : Environment k' n'} (replay : Closure.Reevaluates σ source value) (ρ : Renaming n n') (τ : Renaming k k')
      (slots : ∀ slot, (σ' : Environment k' n').lookup (ρ slot) =
        ((σ : Environment k n).lookup slot).rename τ) :
      Closure.Reevaluates σ' (source.rename ρ) (value.rename τ) :=
    match replay with
    | .syntax environment => .syntax (environment.reindex ρ τ slots)
  termination_by structural replay

  theorem Environment.Reevaluates.reindex {source : Environment n count} {values : Environment k count}
      {σ : Environment k n} {σ' : Environment k' n'} (replay : Environment.Reevaluates σ source values) (ρ : Renaming n n') (τ : Renaming k k')
      (slots : ∀ slot, (σ' : Environment k' n').lookup (ρ slot) =
        ((σ : Environment k n).lookup slot).rename τ) :
      Environment.Reevaluates σ' (source.rename ρ) (values.rename τ) :=
    match count, source, values, replay with
    | _, _, _, .empty => .empty
    | _, _, _, .extend prior value => .extend (prior.reindex ρ τ slots) (value.reindex ρ τ slots)
  termination_by structural replay

  theorem Neutral.Resumes.reindex {source : Neutral n} {value : Value k}
      {σ : Environment k n} {σ' : Environment k' n'} (replay : Neutral.Resumes σ source value) (ρ : Renaming n n') (τ : Renaming k k')
      (slots : ∀ slot, (σ' : Environment k' n').lookup (ρ slot) =
        ((σ : Environment k n).lookup slot).rename τ) :
      Neutral.Resumes σ' (source.rename ρ) (value.rename τ) :=
    match replay with
    | .var slot => by
      simp only [Neutral.rename, ← slots slot]
      exact .var _
    | .app function argument applied =>
      .app (function.reindex ρ τ slots)
        (by simpa only [TypedValue.rename_value] using argument.reindex ρ τ slots) (applied.rename τ)
    | .car pair projected => .car (pair.reindex ρ τ slots) (projected.rename τ)
    | .cdr pair projected => .cdr (pair.reindex ρ τ slots) (projected.rename τ)
    | .indNat target motive base step inducted =>
      .indNat (target.reindex ρ τ slots)
        (by simpa only [TypedValue.rename_value] using motive.reindex ρ τ slots)
        (by simpa only [TypedValue.rename_value] using base.reindex ρ τ slots)
        (by simpa only [TypedValue.rename_value] using step.reindex ρ τ slots) (inducted.rename τ)
    | .replace proof motive base transported =>
      .replace (proof.reindex ρ τ slots)
        (by simpa only [TypedValue.rename_value] using motive.reindex ρ τ slots)
        (by simpa only [TypedValue.rename_value] using base.reindex ρ τ slots) (transported.rename τ)
    | .indAbsurd target type =>
      .indAbsurd (target.reindex ρ τ slots)
        (by simpa only [TypedValue.rename_value] using type.reindex ρ τ slots)
  termination_by structural replay
end

/-- Extending the assignment affects the new slot. An older value
    weakened into the extended scope still reevaluates as before. -/
theorem Value.Reevaluates.underExtension {source : Value n} {σ : Environment k n}
    (replay : Value.Reevaluates σ source value) (argument : Value k) :
    Value.Reevaluates (σ.extend argument) source.weaken value := by
  simpa only [Value.weaken, Value.rename_id] using
    replay.reindex Fin.succ id (σ' := σ.extend argument)
      (fun slot => (Value.rename_id (σ.lookup slot)).symm)

theorem Closure.Reevaluates.underExtension {source : Closure n} {σ : Environment k n}
    (replay : Closure.Reevaluates σ source value) (argument : Value k) :
    Closure.Reevaluates (σ.extend argument) source.weaken value := by
  simpa only [Closure.weaken, Closure.rename_id] using
    replay.reindex Fin.succ id (σ' := σ.extend argument)
      (fun slot => (Value.rename_id (σ.lookup slot)).symm)

theorem Environment.Reevaluates.underExtension {source : Environment n count} {σ : Environment k n}
    (replay : Environment.Reevaluates σ source values) (argument : Value k) :
    Environment.Reevaluates (σ.extend argument) source.weaken values := by
  simpa only [Environment.weaken, Environment.rename_id] using
    replay.reindex Fin.succ id (σ' := σ.extend argument)
      (fun slot => (Value.rename_id (σ.lookup slot)).symm)

mutual
  /-- Restrict a replay of a renamed value to the original slots. The
      assignment must agree at the indices selected by the renaming. -/
  theorem Value.Reevaluates.pullback {σ : Environment k n} {σ' : Environment k m}
      (source : Value n) (ρ : Renaming n m) (slots : ∀ slot, σ'.lookup (ρ slot) = σ.lookup slot)
      (run : Value.Reevaluates σ' (source.rename ρ) value) : Value.Reevaluates σ source value :=
    match source with
    | .pi domain codomain => by
      cases run with
      | pi left right =>
        exact .pi (Value.Reevaluates.pullback domain ρ slots left) (Closure.Reevaluates.pullback codomain ρ slots right)
    | .lam body => by
      cases run with
      | lam replay =>
        exact .lam (Closure.Reevaluates.pullback body ρ slots replay)
    | .sigma domain codomain => by
      cases run with
      | sigma left right =>
        exact .sigma (Value.Reevaluates.pullback domain ρ slots left) (Closure.Reevaluates.pullback codomain ρ slots right)
    | .pair first last => by
      cases run with
      | pair left right =>
        exact .pair (Value.Reevaluates.pullback first ρ slots left) (Value.Reevaluates.pullback last ρ slots right)
    | .add1 predecessor => by
      cases run with
      | add1 replay =>
        exact .add1 (Value.Reevaluates.pullback predecessor ρ slots replay)
    | .eq carrier start finish => by
      cases run with
      | eq type left right =>
        exact .eq (Value.Reevaluates.pullback carrier ρ slots type) (Value.Reevaluates.pullback start ρ slots left)
          (Value.Reevaluates.pullback finish ρ slots right)
    | .neutral _ head => by
      cases run with
      | neutral resumed =>
        exact .neutral (Neutral.Resumes.pullback head ρ slots resumed)
    | .universe _ => by cases run; exact .universe
    | .nat => by cases run; exact .nat
    | .zero => by cases run; exact .zero
    | .same => by cases run; exact .same
    | .trivial => by cases run; exact .trivial
    | .sole => by cases run; exact .sole
    | .absurd => by cases run; exact .absurd
    | .atom => by cases run; exact .atom
    | .quote _ => by cases run; exact .quote
  termination_by structural source

  theorem Closure.Reevaluates.pullback {σ : Environment k n} {σ' : Environment k m}
      (source : Closure n) (ρ : Renaming n m) (slots : ∀ slot, σ'.lookup (ρ slot) = σ.lookup slot)
      (run : Closure.Reevaluates σ' (source.rename ρ) value) : Closure.Reevaluates σ source value :=
    match source with
    | .syntax environment _ => by
      cases run with
      | «syntax» replay =>
        exact .syntax (Environment.Reevaluates.pullback environment ρ slots replay)
  termination_by structural source

  theorem Environment.Reevaluates.pullback {σ : Environment k n} {σ' : Environment k m}
      (source : Environment n count) (ρ : Renaming n m) (slots : ∀ slot, σ'.lookup (ρ slot) = σ.lookup slot)
      (run : Environment.Reevaluates σ' (source.rename ρ) values) : Environment.Reevaluates σ source values :=
    match count, source with
    | _, .empty => by cases run; exact .empty
    | _, .extend prior value => by
      cases run with
      | extend left right =>
        exact .extend (Environment.Reevaluates.pullback prior ρ slots left) (Value.Reevaluates.pullback value ρ slots right)
  termination_by structural source

  theorem Neutral.Resumes.pullback {σ : Environment k n} {σ' : Environment k m}
      (source : Neutral n) (ρ : Renaming n m) (slots : ∀ slot, σ'.lookup (ρ slot) = σ.lookup slot)
      (run : Neutral.Resumes σ' (source.rename ρ) value) : Neutral.Resumes σ source value :=
    match source with
    | .var slot => by
      cases run with
      | var =>
        rw [slots slot]
        exact .var slot
    | .app head ⟨_, argument⟩ => by
      cases run with
      | app fn arg applied =>
        exact .app (Neutral.Resumes.pullback head ρ slots fn)
          (Value.Reevaluates.pullback argument ρ slots arg) applied
    | .car head => by
      cases run with
      | car resumed projected =>
        exact .car (Neutral.Resumes.pullback head ρ slots resumed) projected
    | .cdr head => by
      cases run with
      | cdr resumed projected =>
        exact .cdr (Neutral.Resumes.pullback head ρ slots resumed) projected
    | .indNat head ⟨_, motive⟩ ⟨_, base⟩ ⟨_, step⟩ _ => by
      cases run with
      | indNat resumed M b s inducted =>
        exact .indNat (Neutral.Resumes.pullback head ρ slots resumed)
          (Value.Reevaluates.pullback motive ρ slots M) (Value.Reevaluates.pullback base ρ slots b)
          (Value.Reevaluates.pullback step ρ slots s) inducted
    | .replace head ⟨_, motive⟩ ⟨_, base⟩ _ => by
      cases run with
      | replace resumed M b transported =>
        exact .replace (Neutral.Resumes.pullback head ρ slots resumed)
          (Value.Reevaluates.pullback motive ρ slots M) (Value.Reevaluates.pullback base ρ slots b) transported
    | .indAbsurd head ⟨_, type⟩ _ => by
      cases run with
      | indAbsurd resumed replay =>
        exact .indAbsurd (Neutral.Resumes.pullback head ρ slots resumed)
          (Value.Reevaluates.pullback type ρ slots replay)
  termination_by structural source
end

end Tartlet.Semantics
