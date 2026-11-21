import Tartlet.Proofs.LexicalEvaluation
import Tartlet.Proofs.Reevaluation

/-!
# Replaying values in corresponding slots

When both replays exist, their results retain the lexical
correspondence. A blocked operation that resumes uses the evaluation
theorem for its corresponding operands.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

mutual
  theorem ReindexedValue.replays {a b : Value n} (related : ReindexedValue n a b)
      {s t : Environment m n} (slots : ReindexedSlots s t id id)
      (left : Value.Reevaluates s a x) (right : Value.Reevaluates t b y) :
      ReindexedValue m x y :=
    match related with
    | .universe level => by cases left; cases right; exact .universe level
    | .pi domains families => by
      cases left with
      | pi lhs bodyL =>
        cases right with
        | pi rhs bodyR => exact .pi (domains.replays slots lhs rhs) (families.replays slots bodyL bodyR)
    | .lam bodies => by
      cases left with
      | lam lhs =>
        cases right with
        | lam rhs => exact .lam (bodies.replays slots lhs rhs)
    | .sigma domains families => by
      cases left with
      | sigma lhs bodyL =>
        cases right with
        | sigma rhs bodyR => exact .sigma (domains.replays slots lhs rhs) (families.replays slots bodyL bodyR)
    | .pair first last => by
      cases left with
      | pair firstL lastL =>
        cases right with
        | pair firstR lastR => exact .pair (first.replays slots firstL firstR) (last.replays slots lastL lastR)
    | .nat => by cases left; cases right; exact .nat
    | .zero => by cases left; cases right; exact .zero
    | .add1 predecessors => by
      cases left with
      | add1 lhs =>
        cases right with
        | add1 rhs => exact .add1 (predecessors.replays slots lhs rhs)
    | .eq carriers first last => by
      cases left with
      | eq carrierL firstL lastL =>
        cases right with
        | eq carrierR firstR lastR =>
          exact .eq (carriers.replays slots carrierL carrierR)
            (first.replays slots firstL firstR) (last.replays slots lastL lastR)
    | .same => by cases left; cases right; exact .same
    | .trivial => by cases left; cases right; exact .trivial
    | .sole => by cases left; cases right; exact .sole
    | .absurd => by cases left; cases right; exact .absurd
    | .atom => by cases left; cases right; exact .atom
    | .quote symbol => by cases left; cases right; exact .quote symbol
    | .neutral _ heads => by
      cases left with
      | neutral lhs =>
        cases right with
        | neutral rhs => exact heads.resumes slots lhs rhs
  termination_by structural related

  theorem ReindexedClosure.replays {C D : Closure n} (related : ReindexedClosure n C D)
      {s t : Environment m n} (slots : ReindexedSlots s t id id)
      (left : Closure.Reevaluates s C X) (right : Closure.Reevaluates t D Y) :
      ReindexedClosure m X Y :=
    match related with
    | .lexical first last lookup => by
      cases left with
      | «syntax» lhs =>
        cases right with
        | «syntax» rhs =>
          exact .lexical first last (fun slot => (lookup slot).replays slots (lhs.lookup _) (rhs.lookup _))
  termination_by structural related

  theorem ReindexedNeutral.resumes {p q : Neutral n} (related : ReindexedNeutral n p q)
      {s t : Environment m n} (slots : ReindexedSlots s t id id)
      (left : Neutral.Resumes s p x) (right : Neutral.Resumes t q y) :
      ReindexedValue m x y :=
    match related with
    | .var slot => by cases left; cases right; exact slots slot
    | .app head argument => by
      cases left with
      | app fnL argL appliedL =>
        cases right with
        | app fnR argR appliedR =>
          obtain ⟨_, applied, values⟩ :=
            appliedL.reindexLexical (head.resumes slots fnL fnR) (argument.replaysValue slots argL argR)
          cases applied.deterministic appliedR
          exact values
    | .car pair => by
      cases left with
      | car pairL projectedL =>
        cases right with
        | car pairR projectedR =>
          obtain ⟨_, projected, values⟩ := projectedL.reindexLexical (pair.resumes slots pairL pairR)
          cases projected.deterministic projectedR
          exact values
    | .cdr pair => by
      cases left with
      | cdr pairL projectedL =>
        cases right with
        | cdr pairR projectedR =>
          obtain ⟨_, projected, values⟩ := projectedL.reindexLexical (pair.resumes slots pairL pairR)
          cases projected.deterministic projectedR
          exact values
    | .indNat head motive base step => by
      cases left with
      | indNat headL motiveL baseL stepL indL =>
        cases right with
        | indNat headR motiveR baseR stepR indR =>
          obtain ⟨_, run, values⟩ := indL.reindexLexical (head.resumes slots headL headR)
            (motive.replaysValue slots motiveL motiveR) (base.replaysValue slots baseL baseR)
            (step.replaysValue slots stepL stepR)
          cases run.deterministic indR
          exact values
    | .replace head motive base => by
      cases left with
      | replace headL motiveL baseL runL =>
        cases right with
        | replace headR motiveR baseR runR =>
          obtain ⟨_, run, values⟩ := runL.reindexLexical (head.resumes slots headL headR)
            (motive.replaysValue slots motiveL motiveR) (base.replaysValue slots baseL baseR)
          cases run.deterministic runR
          exact values
    | .indAbsurd head code => by
      cases left with
      | indAbsurd headL codeL =>
        cases right with
        | indAbsurd headR codeR =>
          have heads := head.resumes slots headL headR
          have types := code.replaysValue slots codeL codeR
          cases heads with
          | neutral _ proof => exact .neutral types (.indAbsurd proof (.typed (.universe _) types))
  termination_by structural related

  theorem ReindexedOperand.replaysValue {a b : TypedValue n} (related : ReindexedOperand n a b)
      {s t : Environment m n} (slots : ReindexedSlots s t id id)
      (left : Value.Reevaluates s a.value x) (right : Value.Reevaluates t b.value y) :
      ReindexedValue m x y :=
    match related with
    | .typed _ values => values.replays slots left right
  termination_by structural related
end

mutual
  /-- Replay the same source value at a corresponding slot assignment.
      Its closures keep their source bodies and all their saved slots. -/
  theorem _root_.Tartlet.Semantics.Value.Reevaluates.inCorrespondingSlots
      {s t : Environment m n} {a : Value n} (replay : Value.Reevaluates s a x)
      (slots : ReindexedSlots s t id id) : ∃ y, Value.Reevaluates t a y ∧ ReindexedValue m x y :=
    match replay with
    | .universe => ⟨_, .universe, .universe _⟩
    | .pi domain body => by
      obtain ⟨_, first, domains⟩ := domain.inCorrespondingSlots slots
      obtain ⟨_, last, bodies⟩ := body.inCorrespondingSlots slots
      exact ⟨_, .pi first last, .pi domains bodies⟩
    | .lam body => by
      obtain ⟨_, revised, bodies⟩ := body.inCorrespondingSlots slots
      exact ⟨_, .lam revised, .lam bodies⟩
    | .sigma domain body => by
      obtain ⟨_, first, domains⟩ := domain.inCorrespondingSlots slots
      obtain ⟨_, last, bodies⟩ := body.inCorrespondingSlots slots
      exact ⟨_, .sigma first last, .sigma domains bodies⟩
    | .pair first last => by
      obtain ⟨_, lhs, firsts⟩ := first.inCorrespondingSlots slots
      obtain ⟨_, rhs, lasts⟩ := last.inCorrespondingSlots slots
      exact ⟨_, .pair lhs rhs, .pair firsts lasts⟩
    | .nat => ⟨_, .nat, .nat⟩
    | .zero => ⟨_, .zero, .zero⟩
    | .add1 predecessor => by
      obtain ⟨_, revised, values⟩ := predecessor.inCorrespondingSlots slots
      exact ⟨_, .add1 revised, .add1 values⟩
    | .eq carrier first last => by
      obtain ⟨_, type, carriers⟩ := carrier.inCorrespondingSlots slots
      obtain ⟨_, lhs, firsts⟩ := first.inCorrespondingSlots slots
      obtain ⟨_, rhs, lasts⟩ := last.inCorrespondingSlots slots
      exact ⟨_, .eq type lhs rhs, .eq carriers firsts lasts⟩
    | .same => ⟨_, .same, .same⟩
    | .trivial => ⟨_, .trivial, .trivial⟩
    | .sole => ⟨_, .sole, .sole⟩
    | .absurd => ⟨_, .absurd, .absurd⟩
    | .atom => ⟨_, .atom, .atom⟩
    | .quote => ⟨_, .quote, .quote _⟩
    | .neutral head => by
      obtain ⟨_, resumed, values⟩ := head.inCorrespondingSlots slots
      exact ⟨_, .neutral resumed, values⟩
  termination_by structural replay

  theorem _root_.Tartlet.Semantics.Closure.Reevaluates.inCorrespondingSlots
      {s t : Environment m n} {C : Closure n} (replay : Closure.Reevaluates s C X)
      (slots : ReindexedSlots s t id id) : ∃ Y, Closure.Reevaluates t C Y ∧ ReindexedClosure m X Y :=
    match replay with
    | .syntax saved => by
      obtain ⟨_, revised, captures⟩ := saved.inCorrespondingSlots slots
      exact ⟨_, .syntax revised, ReindexedClosure.sameBody captures _⟩
  termination_by structural replay

  theorem _root_.Tartlet.Semantics.Environment.Reevaluates.inCorrespondingSlots
      {s t : Environment m n} {env : Environment n k} {saved : Environment m k}
      (replay : Environment.Reevaluates s env saved) (slots : ReindexedSlots s t id id) :
      ∃ revised, Environment.Reevaluates t env revised ∧ ReindexedSlots saved revised id id :=
    match replay with
    | .empty => ⟨_, .empty, ReindexedSlots.refl _⟩
    | .extend prior value => by
      obtain ⟨_, earlier, captures⟩ := prior.inCorrespondingSlots slots
      obtain ⟨_, added, values⟩ := value.inCorrespondingSlots slots
      exact ⟨_, .extend earlier added, by simpa only [Renaming.lift_id] using captures.bind values⟩
  termination_by structural replay

  theorem _root_.Tartlet.Semantics.Neutral.Resumes.inCorrespondingSlots
      {s t : Environment m n} {head : Neutral n} (replay : Neutral.Resumes s head x)
      (slots : ReindexedSlots s t id id) : ∃ y, Neutral.Resumes t head y ∧ ReindexedValue m x y :=
    match replay with
    | .var slot => ⟨_, .var slot, slots slot⟩
    | .app function argument applied => by
      obtain ⟨_, fn, functions⟩ := function.inCorrespondingSlots slots
      obtain ⟨_, arg, arguments⟩ := argument.inCorrespondingSlots slots
      obtain ⟨_, run, values⟩ := applied.reindexLexical functions arguments
      exact ⟨_, .app fn arg run, values⟩
    | .car pair projected => by
      obtain ⟨_, revised, pairs⟩ := pair.inCorrespondingSlots slots
      obtain ⟨_, run, values⟩ := projected.reindexLexical pairs
      exact ⟨_, .car revised run, values⟩
    | .cdr pair projected => by
      obtain ⟨_, revised, pairs⟩ := pair.inCorrespondingSlots slots
      obtain ⟨_, run, values⟩ := projected.reindexLexical pairs
      exact ⟨_, .cdr revised run, values⟩
    | .indNat target motive base step inducted => by
      obtain ⟨_, targetRun, targets⟩ := target.inCorrespondingSlots slots
      obtain ⟨_, motiveRun, motives⟩ := motive.inCorrespondingSlots slots
      obtain ⟨_, baseRun, bases⟩ := base.inCorrespondingSlots slots
      obtain ⟨_, stepRun, steps⟩ := step.inCorrespondingSlots slots
      obtain ⟨_, run, values⟩ := inducted.reindexLexical targets motives bases steps
      exact ⟨_, .indNat targetRun motiveRun baseRun stepRun run, values⟩
    | .replace proof motive base transported => by
      obtain ⟨_, proofRun, proofs⟩ := proof.inCorrespondingSlots slots
      obtain ⟨_, motiveRun, motives⟩ := motive.inCorrespondingSlots slots
      obtain ⟨_, baseRun, bases⟩ := base.inCorrespondingSlots slots
      obtain ⟨_, run, values⟩ := transported.reindexLexical proofs motives bases
      exact ⟨_, .replace proofRun motiveRun baseRun run, values⟩
    | .indAbsurd target code => by
      obtain ⟨_, targetRun, targets⟩ := target.inCorrespondingSlots slots
      obtain ⟨_, codeRun, codes⟩ := code.inCorrespondingSlots slots
      cases targets with
      | neutral annotation proofs =>
        cases annotation
        exact ⟨_, .indAbsurd targetRun codeRun, .neutral codes (.indAbsurd proofs (.typed (.universe _) codes))⟩
  termination_by structural replay
end

end Tartlet.Proofs
