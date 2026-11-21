import Tartlet.Proofs.LexicalEvaluation
import Tartlet.Proofs.Conversion

/-!
# Read-back in corresponding lexical slots

Read-back opens closures using corresponding arguments and keeps the
same ambient variable indices. As a result, changing only the layout
of saved lexical slots preserves the quoted term and conversion.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

private theorem ReindexedValue.plainNeutral {A B : Value n}
    (types : ReindexedValue n A B) (plain : PlainNeutralType A) : PlainNeutralType B := by
  cases types <;> exact plain

mutual
  theorem _root_.Tartlet.Semantics.ReadsType.reindexLexical {A B : Value n}
      (read : ReadsType A term) (types : ReindexedValue n A B) : ReadsType B term :=
    match read with
    | .nat => by cases types; exact .nat
    | .atom => by cases types; exact .atom
    | .trivial => by cases types; exact .trivial
    | .absurd => by cases types; exact .absurd
    | .universe _ => by cases types; exact .universe _
    | .pi domain opened body => by
      cases types with
      | pi domains families =>
        obtain ⟨_, revised, related⟩ := opened.reindexLexical (families.rename Fin.succ) domains.fresh
        exact .pi (domain.reindexLexical domains) revised (body.reindexLexical related)
    | .sigma domain opened body => by
      cases types with
      | sigma domains families =>
        obtain ⟨_, revised, related⟩ := opened.reindexLexical (families.rename Fin.succ) domains.fresh
        exact .sigma (domain.reindexLexical domains) revised (body.reindexLexical related)
    | .eq carrier first last => by
      cases types with
      | eq carriers firsts lasts =>
        exact .eq (carrier.reindexLexical carriers) (first.reindexLexical carriers firsts)
          (last.reindexLexical carriers lasts)
    | .neutral head => by
      cases types with
      | neutral annotation heads =>
        cases annotation
        exact .neutral (head.reindexLexical heads)
  termination_by structural read

  theorem _root_.Tartlet.Semantics.ReadsTerm.reindexLexical {A B a b : Value n}
      (read : ReadsTerm A a term) (types : ReindexedValue n A B) (values : ReindexedValue n a b) :
      ReadsTerm B b term :=
    match read with
    | .zero => by cases types; cases values; exact .zero
    | .add1 predecessor => by
      cases types
      cases values with
      | add1 predecessors => exact .add1 (predecessor.reindexLexical .nat predecessors)
    | .sole _ => by cases types; exact .sole _
    | .quote _ => by cases types; cases values; exact .quote _
    | .same => by cases types; cases values; exact .same
    | .universe _ code => by cases types; exact .universe _ (code.reindexLexical values)
    | .lam opened applied body => by
      cases types with
      | pi domains families =>
        obtain ⟨_, revised, fibers⟩ := opened.reindexLexical (families.rename Fin.succ) domains.fresh
        obtain ⟨_, run, outputs⟩ := applied.reindexLexical (values.rename Fin.succ) domains.fresh
        exact .lam revised run (body.reindexLexical fibers outputs)
    | .pair first opened last head tail => by
      cases types with
      | sigma domains families =>
        obtain ⟨_, projected, firsts⟩ := first.reindexLexical values
        obtain ⟨_, revised, fibers⟩ := opened.reindexLexical families firsts
        obtain ⟨_, ran, lasts⟩ := last.reindexLexical values
        exact .pair projected revised ran (head.reindexLexical domains firsts) (tail.reindexLexical fibers lasts)
    | .absurd head => by
      cases types
      cases values with
      | neutral carrier heads =>
        cases carrier
        exact .absurd (head.reindexLexical heads)
    | .neutral plain head => by
      cases values with
      | neutral _ heads => exact .neutral (types.plainNeutral plain) (head.reindexLexical heads)
  termination_by structural read

  theorem _root_.Tartlet.Semantics.ReadsNeutral.reindexLexical {p q : Neutral n}
      (read : ReadsNeutral p term) (related : ReindexedNeutral n p q) : ReadsNeutral q term :=
    match read with
    | .var _ => by cases related; exact .var _
    | .app fn arg => by
      cases related with
      | app heads arguments => exact .app (fn.reindexLexical heads) (arg.reindexLexical arguments.type arguments.value)
    | .car pair => by
      cases related with
      | car heads => exact .car (pair.reindexLexical heads)
    | .cdr pair => by
      cases related with
      | cdr heads => exact .cdr (pair.reindexLexical heads)
    | .indNat level head motive base step => by
      cases related with
      | indNat heads motives bases steps =>
        exact .indNat level (head.reindexLexical heads) (motive.reindexLexical motives.type motives.value)
          (base.reindexLexical bases.type bases.value) (step.reindexLexical steps.type steps.value)
    | .replace level head motive base => by
      cases related with
      | replace heads motives bases =>
        exact .replace level (head.reindexLexical heads) (motive.reindexLexical motives.type motives.value)
          (base.reindexLexical bases.type bases.value)
    | .indAbsurd level head code => by
      cases related with
      | indAbsurd heads codes =>
        exact .indAbsurd level (head.reindexLexical heads) (code.reindexLexical codes.type codes.value)
  termination_by structural read
end

theorem _root_.Tartlet.Semantics.Conversion.TypesAgree.reindexLexical {A B C D : Value n}
    (same : Conversion.TypesAgree A B) (left : ReindexedValue n A C) (right : ReindexedValue n B D) :
    Conversion.TypesAgree C D := by
  obtain ⟨leftTerm, rightTerm, first, last, equal⟩ := same
  exact ⟨leftTerm, rightTerm, first.reindexLexical left, last.reindexLexical right, equal⟩

theorem _root_.Tartlet.Semantics.Conversion.ValuesAgree.reindexLexical {A B a b c d : Value n}
    (same : Conversion.ValuesAgree A a b) (types : ReindexedValue n A B)
    (left : ReindexedValue n a c) (right : ReindexedValue n b d) :
    Conversion.ValuesAgree B c d := by
  obtain ⟨leftTerm, rightTerm, first, last, equal⟩ := same
  exact ⟨leftTerm, rightTerm, first.reindexLexical types left, last.reindexLexical types right, equal⟩

end Tartlet.Proofs
