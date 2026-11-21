import Tartlet.Proofs.Evaluation
import Tartlet.Proofs.ReadBack

/-!
# Corresponding lexical slots

Two closures can store the same body using different slot layouts.
The relation gives the body in a common scope and records which slot
on each side supplies each variable. Ambient variable identities and
the universe indices on blocked eliminators are preserved.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

mutual
  inductive ReindexedValue (n : Nat) : Value n → Value n → Prop where
    | universe (level : Nat) : ReindexedValue n (.universe level) (.universe level)
    | pi : ReindexedValue n A B → ReindexedClosure n C D → ReindexedValue n (.pi A C) (.pi B D)
    | lam : ReindexedClosure n C D → ReindexedValue n (.lam C) (.lam D)
    | sigma : ReindexedValue n A B → ReindexedClosure n C D → ReindexedValue n (.sigma A C) (.sigma B D)
    | pair : ReindexedValue n a b → ReindexedValue n c d → ReindexedValue n (.pair a c) (.pair b d)
    | nat : ReindexedValue n .nat .nat
    | zero : ReindexedValue n .zero .zero
    | add1 : ReindexedValue n a b → ReindexedValue n (.add1 a) (.add1 b)
    | eq : ReindexedValue n A B → ReindexedValue n a b → ReindexedValue n c d →
        ReindexedValue n (.eq A a c) (.eq B b d)
    | same : ReindexedValue n .same .same
    | trivial : ReindexedValue n .trivial .trivial
    | sole : ReindexedValue n .sole .sole
    | absurd : ReindexedValue n .absurd .absurd
    | atom : ReindexedValue n .atom .atom
    | quote (symbol : String) : ReindexedValue n (.quote symbol) (.quote symbol)
    | neutral : ReindexedValue n A B → ReindexedNeutral n q r →
        ReindexedValue n (.neutral A q) (.neutral B r)

  inductive ReindexedClosure (n : Nat) : Closure n → Closure n → Prop where
    | lexical {source : Environment n p} {target : Environment n q} {body : Term (slots + 1)}
        (left : Renaming slots p) (right : Renaming slots q)
        (lookup : ∀ slot, ReindexedValue n (source.lookup (left slot)) (target.lookup (right slot))) :
        ReindexedClosure n (.syntax source (body.rename left.lift)) (.syntax target (body.rename right.lift))

  inductive ReindexedNeutral (n : Nat) : Neutral n → Neutral n → Prop where
    | var (slot : Fin n) : ReindexedNeutral n (.var slot) (.var slot)
    | app : ReindexedNeutral n p q → ReindexedOperand n a b → ReindexedNeutral n (.app p a) (.app q b)
    | car : ReindexedNeutral n p q → ReindexedNeutral n (.car p) (.car q)
    | cdr : ReindexedNeutral n p q → ReindexedNeutral n (.cdr p) (.cdr q)
    | indNat : ReindexedNeutral n p q → ReindexedOperand n F G → ReindexedOperand n a b →
        ReindexedOperand n s t →
        ReindexedNeutral n (.indNat p F a s level) (.indNat q G b t level)
    | replace : ReindexedNeutral n p q → ReindexedOperand n F G → ReindexedOperand n a b →
        ReindexedNeutral n (.replace p F a level) (.replace q G b level)
    | indAbsurd : ReindexedNeutral n p q → ReindexedOperand n A B →
        ReindexedNeutral n (.indAbsurd p A level) (.indAbsurd q B level)

  inductive ReindexedOperand (n : Nat) : TypedValue n → TypedValue n → Prop where
    | typed : ReindexedValue n A B → ReindexedValue n a b → ReindexedOperand n ⟨A, a⟩ ⟨B, b⟩
end

def ReindexedSlots (source : Environment n p) (target : Environment n q)
    (left : Renaming slots p) (right : Renaming slots q) : Prop :=
  ∀ slot, ReindexedValue n (source.lookup (left slot)) (target.lookup (right slot))

theorem ReindexedSlots.bind {source : Environment n p} {target : Environment n q}
    {left : Renaming slots p} {right : Renaming slots q}
    (related : ReindexedSlots source target left right) (arguments : ReindexedValue n a b) :
    ReindexedSlots (source.extend a) (target.extend b) left.lift right.lift := by
  intro slot
  exact Fin.cases arguments related slot

theorem _root_.Tartlet.Semantics.Renaming.lift_id : Renaming.lift (id : Renaming slots slots) = id := by
  funext slot
  exact Fin.cases rfl (fun _ => rfl) slot

theorem _root_.Tartlet.Semantics.Syntax.rename_id (term : Syntax Level n) : term.rename id = term := by
  induction term <;> simp_all [Syntax.rename, Renaming.lift_id]

theorem ReindexedClosure.sameBody {source : Environment n slots} {target : Environment n slots}
    (lookup : ReindexedSlots source target id id) (body : Term (slots + 1)) :
    ReindexedClosure n (.syntax source body) (.syntax target body) := by
  simpa only [Renaming.lift_id, Syntax.rename_id] using ReindexedClosure.lexical (body := body) id id lookup

mutual
  theorem ReindexedValue.refl (value : Value n) : ReindexedValue n value value := by
    cases value <;> constructor <;> first
      | exact ReindexedValue.refl _
      | exact ReindexedClosure.refl _
      | exact ReindexedNeutral.refl _
  termination_by structural value

  theorem ReindexedClosure.refl (closure : Closure n) : ReindexedClosure n closure closure := by
    cases closure with
    | «syntax» saved body => exact ReindexedClosure.sameBody (ReindexedSlots.refl saved) body
  termination_by structural closure

  theorem ReindexedSlots.refl (env : Environment n slots) : ReindexedSlots env env id id := by
    intro slot
    cases env with
    | empty => exact Fin.elim0 slot
    | extend prior value => exact Fin.cases (ReindexedValue.refl value) (ReindexedSlots.refl prior) slot
  termination_by structural env

  theorem ReindexedNeutral.refl (head : Neutral n) : ReindexedNeutral n head head := by
    cases head <;> constructor <;> first
      | exact ReindexedNeutral.refl _
      | exact ReindexedOperand.refl _
  termination_by structural head

  theorem ReindexedOperand.refl (operand : TypedValue n) : ReindexedOperand n operand operand := by
    cases operand
    exact .typed (ReindexedValue.refl _) (ReindexedValue.refl _)
  termination_by structural operand
end

mutual
  theorem ReindexedValue.symm {a b : Value n} (related : ReindexedValue n a b) : ReindexedValue n b a :=
    match related with
    | .universe level => .universe level
    | .pi domain body => .pi domain.symm body.symm
    | .lam body => .lam body.symm
    | .sigma domain body => .sigma domain.symm body.symm
    | .pair first last => .pair first.symm last.symm
    | .nat => .nat
    | .zero => .zero
    | .add1 predecessor => .add1 predecessor.symm
    | .eq carrier first last => .eq carrier.symm first.symm last.symm
    | .same => .same
    | .trivial => .trivial
    | .sole => .sole
    | .absurd => .absurd
    | .atom => .atom
    | .quote symbol => .quote symbol
    | .neutral type head => .neutral type.symm head.symm
  termination_by structural related

  theorem ReindexedClosure.symm {C D : Closure n} (related : ReindexedClosure n C D) : ReindexedClosure n D C :=
    match related with
    | .lexical left right lookup => .lexical right left (fun slot => (lookup slot).symm)
  termination_by structural related

  theorem ReindexedNeutral.symm {q r : Neutral n} (related : ReindexedNeutral n q r) : ReindexedNeutral n r q :=
    match related with
    | .var slot => .var slot
    | .app fn arg => .app fn.symm arg.symm
    | .car pair => .car pair.symm
    | .cdr pair => .cdr pair.symm
    | .indNat head motive base step => .indNat head.symm motive.symm base.symm step.symm
    | .replace head motive base => .replace head.symm motive.symm base.symm
    | .indAbsurd head type => .indAbsurd head.symm type.symm
  termination_by structural related

  theorem ReindexedOperand.symm {a b : TypedValue n} (related : ReindexedOperand n a b) : ReindexedOperand n b a :=
    match related with
    | .typed types values => .typed types.symm values.symm
  termination_by structural related
end

mutual
  theorem ReindexedValue.rename {a b : Value n} (related : ReindexedValue n a b) (ρ : Renaming n m) :
      ReindexedValue m (a.rename ρ) (b.rename ρ) :=
    match related with
    | .universe level => .universe level
    | .pi domain body => .pi (domain.rename ρ) (body.rename ρ)
    | .lam body => .lam (body.rename ρ)
    | .sigma domain body => .sigma (domain.rename ρ) (body.rename ρ)
    | .pair first last => .pair (first.rename ρ) (last.rename ρ)
    | .nat => .nat
    | .zero => .zero
    | .add1 predecessor => .add1 (predecessor.rename ρ)
    | .eq carrier first last => .eq (carrier.rename ρ) (first.rename ρ) (last.rename ρ)
    | .same => .same
    | .trivial => .trivial
    | .sole => .sole
    | .absurd => .absurd
    | .atom => .atom
    | .quote symbol => .quote symbol
    | .neutral type head => .neutral (type.rename ρ) (head.rename ρ)
  termination_by structural related

  theorem ReindexedClosure.rename {C D : Closure n} (related : ReindexedClosure n C D) (ρ : Renaming n m) :
      ReindexedClosure m (C.rename ρ) (D.rename ρ) :=
    match related with
    | .lexical left right lookup =>
      .lexical left right (fun slot => by
        simpa only [Environment.lookup_rename] using (lookup slot).rename ρ)
  termination_by structural related

  theorem ReindexedNeutral.rename {q r : Neutral n} (related : ReindexedNeutral n q r) (ρ : Renaming n m) :
      ReindexedNeutral m (q.rename ρ) (r.rename ρ) :=
    match related with
    | .var slot => .var (ρ slot)
    | .app fn arg => .app (fn.rename ρ) (arg.rename ρ)
    | .car pair => .car (pair.rename ρ)
    | .cdr pair => .cdr (pair.rename ρ)
    | .indNat head motive base step => .indNat (head.rename ρ) (motive.rename ρ) (base.rename ρ) (step.rename ρ)
    | .replace head motive base => .replace (head.rename ρ) (motive.rename ρ) (base.rename ρ)
    | .indAbsurd head type => .indAbsurd (head.rename ρ) (type.rename ρ)
  termination_by structural related

  theorem ReindexedOperand.rename {a b : TypedValue n} (related : ReindexedOperand n a b) (ρ : Renaming n m) :
      ReindexedOperand m (a.rename ρ) (b.rename ρ) :=
    match related with
    | .typed types values => .typed (types.rename ρ) (values.rename ρ)
  termination_by structural related
end

theorem ReindexedClosure.constant {a b : Value n} (related : ReindexedValue n a b) :
    ReindexedClosure n (.constant a) (.constant b) := by
  apply sameBody
  simpa only [Renaming.lift_id] using (ReindexedSlots.refl (.empty : Environment n 0)).bind related

theorem ReindexedValue.fresh {A B : Value n} (related : ReindexedValue n A B) :
    ReindexedValue (n + 1) A.freshNeutral B.freshNeutral :=
  .neutral (related.rename Fin.succ) (.var 0)

theorem ReindexedValue.indNatStepType {F G : Value n} (related : ReindexedValue n F G) :
    ReindexedValue n (indNatStepType F) (indNatStepType G) := by
  refine .pi .nat (ReindexedClosure.sameBody ?_ _)
  simpa only [Renaming.lift_id] using (ReindexedSlots.refl (.empty : Environment n 0)).bind related

theorem ReindexedOperand.type {a b : TypedValue n} (related : ReindexedOperand n a b) :
    ReindexedValue n a.type b.type := by
  cases related with | typed types _ => exact types

theorem ReindexedOperand.value {a b : TypedValue n} (related : ReindexedOperand n a b) :
    ReindexedValue n a.value b.value := by
  cases related with | typed _ values => exact values

end Tartlet.Proofs
