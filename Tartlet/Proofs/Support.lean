import Tartlet.Proofs.ReplayComposition

/-!
# The ambient slots used by a semantic value

A closure body uses lexical slots. Its ambient support comes from its
captured values. Stored types and operands contribute to the support of
a neutral, so the invariant applies to both evaluation and read-back.
-/

namespace Tartlet.Semantics

mutual
  def Value.Supported (allowed : Fin n → Prop) (value : Value n) : Prop :=
    match value with
    | .pi domain body | .sigma domain body => domain.Supported allowed ∧ body.Supported allowed
    | .lam body => body.Supported allowed
    | .pair head tail => head.Supported allowed ∧ tail.Supported allowed
    | .add1 predecessor => predecessor.Supported allowed
    | .eq carrier left right => carrier.Supported allowed ∧ left.Supported allowed ∧ right.Supported allowed
    | .neutral type head => type.Supported allowed ∧ head.Supported allowed
    | _ => True

  def Closure.Supported (allowed : Fin n → Prop) (body : Closure n) : Prop :=
    match body with
    | .syntax env _ => env.Supported allowed

  def Environment.Supported (allowed : Fin n → Prop) (env : Environment n slots) : Prop :=
    match env with
    | .empty => True
    | .extend env value => env.Supported allowed ∧ value.Supported allowed

  def Neutral.Supported (allowed : Fin n → Prop) (head : Neutral n) : Prop :=
    match head with
    | .var slot => allowed slot
    | .app head operand => head.Supported allowed ∧ operand.Supported allowed
    | .car head | .cdr head => head.Supported allowed
    | .replace proof motive base _ =>
      proof.Supported allowed ∧ motive.Supported allowed ∧ base.Supported allowed
    | .indAbsurd proof code _ => proof.Supported allowed ∧ code.Supported allowed
    | .indNat target motive base step _ =>
      target.Supported allowed ∧ motive.Supported allowed ∧ base.Supported allowed ∧ step.Supported allowed

  def TypedValue.Supported (allowed : Fin n → Prop) (operand : TypedValue n) : Prop :=
    match operand with
    | ⟨type, value⟩ => type.Supported allowed ∧ value.Supported allowed
end

theorem TypedValue.Supported.value {operand : TypedValue n} (support : operand.Supported allowed) :
    operand.value.Supported allowed := by
  cases operand
  exact support.2

theorem Environment.Supported.lookup {env : Environment n slots}
    (supported : env.Supported allowed) (slot : Fin slots) :
    (env.lookup slot).Supported allowed := by
  induction slots with
  | zero => exact Fin.elim0 slot
  | succ slots ih =>
    cases env with
    | extend prior value => exact Fin.cases supported.2 (fun slot => ih supported.1 slot) slot

mutual
  theorem Value.Supported.rename {value : Value n} (supported : value.Supported allowed)
      (ρ : Renaming n m) (preserves : ∀ slot, allowed slot → revised (ρ slot)) :
      (value.rename ρ).Supported revised := by
    cases value with
    | pi domain body | sigma domain body =>
      exact ⟨Value.Supported.rename (value := domain) supported.1 ρ preserves,
        Closure.Supported.rename (body := body) supported.2 ρ preserves⟩
    | lam body => exact Closure.Supported.rename (body := body) supported ρ preserves
    | pair head tail =>
      exact ⟨Value.Supported.rename (value := head) supported.1 ρ preserves,
        Value.Supported.rename (value := tail) supported.2 ρ preserves⟩
    | add1 predecessor => exact Value.Supported.rename (value := predecessor) supported ρ preserves
    | eq carrier left right =>
      exact ⟨Value.Supported.rename (value := carrier) supported.1 ρ preserves,
        Value.Supported.rename (value := left) supported.2.1 ρ preserves,
        Value.Supported.rename (value := right) supported.2.2 ρ preserves⟩
    | neutral type head =>
      exact ⟨Value.Supported.rename (value := type) supported.1 ρ preserves,
        Neutral.Supported.rename (head := head) supported.2 ρ preserves⟩
    | _ => trivial
  termination_by structural value

  theorem Closure.Supported.rename {body : Closure n} (supported : body.Supported allowed)
      (ρ : Renaming n m) (preserves : ∀ slot, allowed slot → revised (ρ slot)) :
      (body.rename ρ).Supported revised := by
    cases body with
    | «syntax» env _ => exact Environment.Supported.rename (env := env) supported ρ preserves
  termination_by structural body

  theorem Environment.Supported.rename {env : Environment n slots} (supported : env.Supported allowed)
      (ρ : Renaming n m) (preserves : ∀ slot, allowed slot → revised (ρ slot)) :
      (env.rename ρ).Supported revised := by
    cases env with
    | empty => trivial
    | extend prior value =>
      exact ⟨Environment.Supported.rename (env := prior) supported.1 ρ preserves,
        Value.Supported.rename (value := value) supported.2 ρ preserves⟩
  termination_by structural env

  theorem Neutral.Supported.rename {head : Neutral n} (supported : head.Supported allowed)
      (ρ : Renaming n m) (preserves : ∀ slot, allowed slot → revised (ρ slot)) :
      (head.rename ρ).Supported revised := by
    cases head with
    | var slot => exact preserves slot supported
    | app head operand =>
      exact ⟨Neutral.Supported.rename (head := head) supported.1 ρ preserves,
        TypedValue.Supported.rename (operand := operand) supported.2 ρ preserves⟩
    | car head | cdr head => exact Neutral.Supported.rename (head := head) supported ρ preserves
    | replace proof motive base _ =>
      exact ⟨Neutral.Supported.rename (head := proof) supported.1 ρ preserves,
        TypedValue.Supported.rename (operand := motive) supported.2.1 ρ preserves,
        TypedValue.Supported.rename (operand := base) supported.2.2 ρ preserves⟩
    | indAbsurd target code _ =>
      exact ⟨Neutral.Supported.rename (head := target) supported.1 ρ preserves,
        TypedValue.Supported.rename (operand := code) supported.2 ρ preserves⟩
    | indNat target motive base step _ =>
      exact ⟨Neutral.Supported.rename (head := target) supported.1 ρ preserves,
        TypedValue.Supported.rename (operand := motive) supported.2.1 ρ preserves,
        TypedValue.Supported.rename (operand := base) supported.2.2.1 ρ preserves,
        TypedValue.Supported.rename (operand := step) supported.2.2.2 ρ preserves⟩
  termination_by structural head

  theorem TypedValue.Supported.rename {operand : TypedValue n} (supported : operand.Supported allowed)
      (ρ : Renaming n m) (preserves : ∀ slot, allowed slot → revised (ρ slot)) :
      (operand.rename ρ).Supported revised := by
    cases operand with
    | mk type value =>
      exact ⟨Value.Supported.rename (value := type) supported.1 ρ preserves,
        Value.Supported.rename (value := value) supported.2 ρ preserves⟩
  termination_by structural operand
end

theorem ProjectsFirst.supported {pair : Value n} (projected : ProjectsFirst pair value)
    (supported : pair.Supported allowed) : value.Supported allowed := by
  cases projected with
  | pair => exact supported.1
  | neutral => exact ⟨supported.1.1, supported.2⟩

local macro "eval_support " recursor:ident run:ident allowed:ident : tactic =>
  `(tactic| (
    refine $recursor
      (motive_1 := fun env _ value _ => env.Supported $allowed → value.Supported $allowed)
      (motive_2 := fun fn arg value _ => fn.Supported $allowed → arg.Supported $allowed → value.Supported $allowed)
      (motive_3 := fun pair value _ => pair.Supported $allowed → value.Supported $allowed)
      (motive_4 := fun proof motive base _ value _ =>
        proof.Supported $allowed → motive.Supported $allowed → base.Supported $allowed → value.Supported $allowed)
      (motive_5 := fun target motive base step _ value _ =>
        target.Supported $allowed → motive.Supported $allowed → base.Supported $allowed →
          step.Supported $allowed → value.Supported $allowed)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ $run
    all_goals
      intros
      try simp only [Value.Supported, Closure.Supported, Environment.Supported,
        Neutral.Supported, TypedValue.Supported, Closure.constant, indNatStepType] at *
    all_goals
      first
      | trivial
      | exact Environment.Supported.lookup (by assumption) _
      | grind [ProjectsFirst.supported]
  ))

theorem Evaluates.supported {env : Environment n slots} {allowed : Fin n → Prop}
    (run : Evaluates env term value) (supported : env.Supported allowed) :
    value.Supported allowed := by
  revert supported
  eval_support Evaluates.rec run allowed

theorem Applies.supported {function argument value : Value n} {allowed : Fin n → Prop}
    (run : Applies function argument value) (supportsFn : function.Supported allowed)
    (supportsArg : argument.Supported allowed) : value.Supported allowed := by
  revert supportsFn supportsArg
  eval_support Applies.rec run allowed

mutual
  /-- A replay depends only on the assignment at the source's supported slots. -/
  theorem Value.Reevaluates.agreeOn {s t : Environment m n} {value : Value n}
      (run : Value.Reevaluates s value result) (support : value.Supported allowed)
      (agree : ∀ slot, allowed slot → s.lookup slot = t.lookup slot) :
      Value.Reevaluates t value result :=
    match run with
    | .universe => .universe
    | .pi domain body => .pi (domain.agreeOn support.1 agree) (body.agreeOn support.2 agree)
    | .lam body => .lam (body.agreeOn support agree)
    | .sigma domain body => .sigma (domain.agreeOn support.1 agree) (body.agreeOn support.2 agree)
    | .pair first second => .pair (first.agreeOn support.1 agree) (second.agreeOn support.2 agree)
    | .nat => .nat
    | .zero => .zero
    | .add1 predecessor => .add1 (predecessor.agreeOn support agree)
    | .eq carrier left right =>
      .eq (carrier.agreeOn support.1 agree) (left.agreeOn support.2.1 agree)
        (right.agreeOn support.2.2 agree)
    | .same => .same
    | .trivial => .trivial
    | .sole => .sole
    | .absurd => .absurd
    | .atom => .atom
    | .quote => .quote
    | .neutral head => .neutral (head.agreeOn support.2 agree)
  termination_by structural run

  theorem Closure.Reevaluates.agreeOn {s t : Environment m n} {body : Closure n}
      (run : Closure.Reevaluates s body result) (support : body.Supported allowed)
      (agree : ∀ slot, allowed slot → s.lookup slot = t.lookup slot) :
      Closure.Reevaluates t body result :=
    match run with
    | .syntax env => .syntax (env.agreeOn support agree)
  termination_by structural run

  theorem Environment.Reevaluates.agreeOn {s t : Environment m n} {env : Environment n slots}
      (run : Environment.Reevaluates s env result) (support : env.Supported allowed)
      (agree : ∀ slot, allowed slot → s.lookup slot = t.lookup slot) :
      Environment.Reevaluates t env result :=
    match run with
    | .empty => .empty
    | .extend prior value => .extend (prior.agreeOn support.1 agree) (value.agreeOn support.2 agree)
  termination_by structural run

  theorem Neutral.Resumes.agreeOn {s t : Environment m n} {head : Neutral n}
      (run : Neutral.Resumes s head result) (support : head.Supported allowed)
      (agree : ∀ slot, allowed slot → s.lookup slot = t.lookup slot) :
      Neutral.Resumes t head result :=
    match run with
    | .var slot => by
      rw [agree slot support]
      exact .var slot
    | .app function argument applied =>
      .app (function.agreeOn support.1 agree) (argument.agreeOn support.2.value agree) applied
    | .car pair projected => .car (pair.agreeOn support agree) projected
    | .cdr pair projected => .cdr (pair.agreeOn support agree) projected
    | .indNat target motive base step inducted =>
      .indNat (target.agreeOn support.1 agree) (motive.agreeOn support.2.1.value agree)
        (base.agreeOn support.2.2.1.value agree) (step.agreeOn support.2.2.2.value agree) inducted
    | .replace proof motive base transported =>
      .replace (proof.agreeOn support.1 agree) (motive.agreeOn support.2.1.value agree)
        (base.agreeOn support.2.2.value agree) transported
    | .indAbsurd target code =>
      .indAbsurd (target.agreeOn support.1 agree) (code.agreeOn support.2.value agree)
  termination_by structural run
end

end Tartlet.Semantics
