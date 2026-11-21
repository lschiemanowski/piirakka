import Tartlet.Proofs.LexicalSlots

/-!
# Evaluation in corresponding lexical slots

Moving the lexical variables of a term and supplying related values
in their new slots preserves its evaluation. A later beta step
uses the saved correspondence, extended by the two arguments.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

theorem _root_.Tartlet.Semantics.ProjectsFirst.reindexLexical {p q a : Value n}
    (run : ProjectsFirst p a) (pairs : ReindexedValue n p q) :
    ∃ b, ProjectsFirst q b ∧ ReindexedValue n a b := by
  cases run with
  | pair =>
    cases pairs with
    | pair first _ => exact ⟨_, .pair, first⟩
  | neutral =>
    cases pairs with
    | neutral types head =>
      cases types with
      | sigma domain _ => exact ⟨_, .neutral, .neutral domain (.car head)⟩

private theorem ReindexedClosure.openLeft {env : Environment n p} {body : Term (p + 1)}
    {other : Closure n} (related : ReindexedClosure n (.syntax env body) other) :
    ∃ (slots q : Nat) (common : Term (slots + 1)) (target : Environment n q)
      (left : Renaming slots p) (right : Renaming slots q),
      body = common.rename left.lift ∧ other = .syntax target (common.rename right.lift) ∧
      ReindexedSlots env target left right := by
  cases related with
  | lexical left right lookup => exact ⟨_, _, _, _, left, right, rfl, rfl, lookup⟩

mutual
  theorem _root_.Tartlet.Semantics.Evaluates.reindexLexical {env : Environment n p} {term : Term p}
      (run : Evaluates env term value) {common : Term slots} {left : Renaming slots p}
      {target : Environment n q} {right : Renaming slots q}
      (lookup : ReindexedSlots env target left right) (same : term = common.rename left) :
      ∃ revised, Evaluates target (common.rename right) revised ∧ ReindexedValue n value revised :=
    match run with
    | .var index => by
      (cases common <;> simp [Syntax.rename] at same)
      subst index
      exact ⟨_, .var _, lookup _⟩
    | .the _ body => by
      (cases common <;> simp [Syntax.rename] at same)
      obtain ⟨_, evaluated, related⟩ := body.reindexLexical lookup same.2
      exact ⟨_, .the _ evaluated, related⟩
    | .lam body => by
      (cases common <;> simp [Syntax.rename] at same)
      subst body
      exact ⟨_, .lam _, .lam (.lexical left right lookup)⟩
    | .pi body domain => by
      (cases common <;> simp [Syntax.rename] at same)
      obtain ⟨_, evaluated, related⟩ := domain.reindexLexical lookup same.1
      rw [same.2]
      exact ⟨_, .pi _ evaluated, .pi related (.lexical left right lookup)⟩
    | .sigma body domain => by
      (cases common <;> simp [Syntax.rename] at same)
      obtain ⟨_, evaluated, related⟩ := domain.reindexLexical lookup same.1
      rw [same.2]
      exact ⟨_, .sigma _ evaluated, .sigma related (.lexical left right lookup)⟩
    | .app function argument applied => by
      (cases common <;> simp [Syntax.rename] at same)
      obtain ⟨_, fn, functions⟩ := function.reindexLexical lookup same.1
      obtain ⟨_, arg, arguments⟩ := argument.reindexLexical lookup same.2
      obtain ⟨_, application, values⟩ := applied.reindexLexical functions arguments
      exact ⟨_, .app fn arg application, values⟩
    | .cons first last => by
      (cases common <;> simp [Syntax.rename] at same)
      obtain ⟨_, a, related⟩ := first.reindexLexical lookup same.1
      obtain ⟨_, b, others⟩ := last.reindexLexical lookup same.2
      exact ⟨_, .cons a b, .pair related others⟩
    | .car pair projected => by
      (cases common <;> simp [Syntax.rename] at same)
      obtain ⟨_, evaluated, pairs⟩ := pair.reindexLexical lookup same
      obtain ⟨_, result, related⟩ := projected.reindexLexical pairs
      exact ⟨_, .car evaluated result, related⟩
    | .cdr pair projected => by
      (cases common <;> simp [Syntax.rename] at same)
      obtain ⟨_, evaluated, pairs⟩ := pair.reindexLexical lookup same
      obtain ⟨_, result, related⟩ := projected.reindexLexical pairs
      exact ⟨_, .cdr evaluated result, related⟩
    | .universe level => by
      (cases common <;> simp [Syntax.rename] at same)
      subst level
      exact ⟨_, .universe _, .universe _⟩
    | .nat => by (cases common <;> simp [Syntax.rename] at same); exact ⟨_, .nat, .nat⟩
    | .atom => by (cases common <;> simp [Syntax.rename] at same); exact ⟨_, .atom, .atom⟩
    | .trivial => by (cases common <;> simp [Syntax.rename] at same); exact ⟨_, .trivial, .trivial⟩
    | .absurd => by (cases common <;> simp [Syntax.rename] at same); exact ⟨_, .absurd, .absurd⟩
    | .zero => by (cases common <;> simp [Syntax.rename] at same); exact ⟨_, .zero, .zero⟩
    | .add1 predecessor => by
      (cases common <;> simp [Syntax.rename] at same)
      obtain ⟨_, evaluated, values⟩ := predecessor.reindexLexical lookup same
      exact ⟨_, .add1 evaluated, .add1 values⟩
    | .sole => by (cases common <;> simp [Syntax.rename] at same); exact ⟨_, .sole, .sole⟩
    | .quote symbol => by
      (cases common <;> simp [Syntax.rename] at same)
      subst symbol
      exact ⟨_, .quote _, .quote _⟩
    | .eq carrier first last => by
      (cases common <;> simp [Syntax.rename] at same)
      obtain ⟨_, type, types⟩ := carrier.reindexLexical lookup same.1
      obtain ⟨_, a, firsts⟩ := first.reindexLexical lookup same.2.1
      obtain ⟨_, b, lasts⟩ := last.reindexLexical lookup same.2.2
      exact ⟨_, .eq type a b, .eq types firsts lasts⟩
    | .same => by (cases common <;> simp [Syntax.rename] at same); exact ⟨_, .same, .same⟩
    | .replace level proof motive base transported => by
      (cases common <;> simp [Syntax.rename] at same)
      obtain ⟨_, p, proofs⟩ := proof.reindexLexical lookup same.1
      obtain ⟨_, M, motives⟩ := motive.reindexLexical lookup same.2.1
      obtain ⟨_, b, bases⟩ := base.reindexLexical lookup same.2.2.1
      obtain ⟨_, result, related⟩ := transported.reindexLexical proofs motives bases
      rw [same.2.2.2] at result
      exact ⟨_, .replace _ p M b result, related⟩
    | .indAbsurd level subject type => by
      (cases common <;> simp [Syntax.rename] at same)
      obtain ⟨_, p, proofs⟩ := subject.reindexLexical lookup same.1
      obtain ⟨_, A, types⟩ := type.reindexLexical lookup same.2.1
      cases proofs with
      | neutral carrier heads =>
        cases carrier
        cases same.2.2
        exact ⟨_, .indAbsurd _ p A, .neutral types (.indAbsurd heads (.typed (.universe _) types))⟩
    | .indNat level subject motive base step inductionRun => by
      (cases common <;> simp [Syntax.rename] at same)
      obtain ⟨_, t, targets⟩ := subject.reindexLexical lookup same.1
      obtain ⟨_, M, motives⟩ := motive.reindexLexical lookup same.2.1
      obtain ⟨_, b, bases⟩ := base.reindexLexical lookup same.2.2.1
      obtain ⟨_, s, steps⟩ := step.reindexLexical lookup same.2.2.2.1
      obtain ⟨_, result, related⟩ := inductionRun.reindexLexical targets motives bases steps
      rw [same.2.2.2.2] at result
      exact ⟨_, .indNat _ t M b s result, related⟩
  termination_by structural run

  theorem _root_.Tartlet.Semantics.Applies.reindexLexical {f g a b value : Value n}
      (run : Applies f a value) (functions : ReindexedValue n f g) (arguments : ReindexedValue n a b) :
      ∃ revised, Applies g b revised ∧ ReindexedValue n value revised :=
    match run with
    | .beta body => by
      cases functions with
      | lam closures =>
        obtain ⟨_, _, _, _, _, _, same, rewritten, lookup⟩ := closures.openLeft
        obtain ⟨_, evaluated, related⟩ := body.reindexLexical (lookup.bind arguments) same
        rw [rewritten]
        exact ⟨_, .beta evaluated, related⟩
    | .neutral fiber => by
      cases functions with
      | neutral types heads =>
        cases types with
        | pi domains families =>
          obtain ⟨_, applied, related⟩ := fiber.reindexLexical (.lam families) arguments
          exact ⟨_, .neutral applied, .neutral related (.app heads (.typed domains arguments))⟩
  termination_by structural run

  theorem _root_.Tartlet.Semantics.ProjectsSecond.reindexLexical {p q a : Value n}
      (run : ProjectsSecond p a) (pairs : ReindexedValue n p q) :
      ∃ b, ProjectsSecond q b ∧ ReindexedValue n a b :=
    match run with
    | .pair => by
      cases pairs with | pair _ last => exact ⟨_, .pair, last⟩
    | .neutral fiber => by
      cases pairs with
      | neutral types heads =>
        cases types with
        | sigma domains families =>
          obtain ⟨_, result, related⟩ := fiber.reindexLexical (.lam families) (.neutral domains (.car heads))
          exact ⟨_, .neutral result, .neutral related (.cdr heads)⟩
  termination_by structural run

  theorem _root_.Tartlet.Semantics.Transports.reindexLexical {p q F G a b value : Value n}
      (run : Transports p F a level value)
      (proofs : ReindexedValue n p q) (motives : ReindexedValue n F G) (bases : ReindexedValue n a b) :
      ∃ revised, Transports q G b level revised ∧ ReindexedValue n value revised :=
    match run with
    | .same => by cases proofs; exact ⟨_, .same, bases⟩
    | .neutral first last => by
      cases proofs with
      | neutral types heads =>
        cases types with
        | eq carriers initial final =>
          obtain ⟨_, left, baseTypes⟩ := first.reindexLexical motives initial
          obtain ⟨_, right, results⟩ := last.reindexLexical motives final
          exact ⟨_, .neutral left right, .neutral results
            (.replace heads (.typed (.pi carriers (.constant (.universe _))) motives) (.typed baseTypes bases))⟩
  termination_by structural run

  theorem _root_.Tartlet.Semantics.Inducts.reindexLexical {k l F G a b s t value : Value n}
      (run : Inducts k F a s level value) (targets : ReindexedValue n k l)
      (motives : ReindexedValue n F G) (bases : ReindexedValue n a b) (steps : ReindexedValue n s t) :
      ∃ revised, Inducts l G b t level revised ∧ ReindexedValue n value revised :=
    match run with
    | .zero => by cases targets; exact ⟨_, .zero, bases⟩
    | .add1 first hypothesis last => by
      cases targets with
      | add1 predecessors =>
        obtain ⟨_, applied, functions⟩ := first.reindexLexical steps predecessors
        obtain ⟨_, recursive, hypotheses⟩ := hypothesis.reindexLexical predecessors motives bases steps
        obtain ⟨_, result, related⟩ := last.reindexLexical functions hypotheses
        exact ⟨_, .add1 applied recursive result, related⟩
    | .neutral atZero atTarget => by
      cases targets with
      | neutral types heads =>
        cases types
        obtain ⟨_, zero, baseTypes⟩ := atZero.reindexLexical motives .zero
        obtain ⟨_, target, results⟩ := atTarget.reindexLexical motives (.neutral .nat heads)
        exact ⟨_, .neutral zero target, .neutral results
          (.indNat heads (.typed (.pi .nat (.constant (.universe _))) motives) (.typed baseTypes bases)
            (.typed motives.indNatStepType steps))⟩
  termination_by structural run
end

theorem _root_.Tartlet.Semantics.AppliesClosure.reindexLexical {C D : Closure n} {a b value : Value n}
    (run : AppliesClosure C a value) (closures : ReindexedClosure n C D) (arguments : ReindexedValue n a b) :
    ∃ revised, AppliesClosure D b revised ∧ ReindexedValue n value revised :=
  Applies.reindexLexical run (.lam closures) arguments

end Tartlet.Proofs
