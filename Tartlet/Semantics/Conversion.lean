import Tartlet.Semantics.ReadBack

/-!
# Definitional equality

The spec first compares normal forms structurally, with a special equation
for `Absurd` annotations. It then defines conversion by evaluating the
operands and comparing their read-backs. The conversion judgments assume
well-typed inputs, as in `def-conversion`.

Spec references use the labels in `docs/language-spec.tex`,
relative to the project root.
-/

namespace Tartlet.Semantics

/-- Structural comparison from `def-normal-comparison`. The shared scope
    and de Bruijn indices account for bound-variable renaming and preserve
    the identity of free variables. -/
def sameNormalStructure (left right : Expr n) : Prop :=
  match left, right with
  | .var i, .var j => i = j
  | .universe i, .universe j => i = j
  | .quote a, .quote b => a = b
  -- The equation `(t : Absurd) ≃ (u : Absurd)` applies at every depth.
  | .the .absurd _, .the .absurd _ => True
  | .the a t, .the b u => sameNormalStructure a b ∧ sameNormalStructure t u
  | .pi a b, .pi a' b' => sameNormalStructure a a' ∧ sameNormalStructure b b'
  | .lam t, .lam u => sameNormalStructure t u
  | .app f a, .app g b => sameNormalStructure f g ∧ sameNormalStructure a b
  | .sigma a b, .sigma a' b' => sameNormalStructure a a' ∧ sameNormalStructure b b'
  | .cons a d, .cons a' d' => sameNormalStructure a a' ∧ sameNormalStructure d d'
  | .car p, .car q | .cdr p, .cdr q | .add1 p, .add1 q => sameNormalStructure p q
  | .indNat t m b s _, .indNat t' m' b' s' _ =>
    sameNormalStructure t t' ∧ sameNormalStructure m m' ∧ sameNormalStructure b b' ∧ sameNormalStructure s s'
  | .eq a t u, .eq b t' u' => sameNormalStructure a b ∧ sameNormalStructure t t' ∧ sameNormalStructure u u'
  | .replace p m b _, .replace p' m' b' _ =>
    sameNormalStructure p p' ∧ sameNormalStructure m m' ∧ sameNormalStructure b b'
  | .indAbsurd p a _, .indAbsurd q b _ => sameNormalStructure p q ∧ sameNormalStructure a b
  | .nat, .nat | .zero, .zero | .same, .same | .trivial, .trivial
  | .sole, .sole | .absurd, .absurd | .atom, .atom => True
  | _, _ => False
termination_by structural left

/-- `NormalEq left right` is the spec's normal-form comparison. Erasing
    inferred eliminator levels removes the implementation metadata while
    preserving the universe constructors and all written annotations.
    See `def-normal-comparison`. -/
-- ANCHOR: NormalEq
def NormalEq (left right : Term n) : Prop :=
  sameNormalStructure left.eraseLevels right.eraseLevels
-- ANCHOR_END: NormalEq

namespace Conversion

/-- Two semantic types agree when their type read-backs are equal normal
    forms. This is the comparison on evaluated types in `eq-conversion`. -/
-- ANCHOR: TypesAgree
def TypesAgree (left right : Value n) : Prop :=
  ∃ leftTerm rightTerm,
    ReadsType left leftTerm ∧ ReadsType right rightTerm ∧
      NormalEq leftTerm rightTerm
-- ANCHOR_END: TypesAgree

/-- Two semantic values agree at `type` when reading both back at that
    type gives equal normal forms. See the term equation in `eq-conversion`. -/
-- ANCHOR: ValuesAgree
def ValuesAgree (type left right : Value n) : Prop :=
  ∃ leftTerm rightTerm,
    ReadsTerm type left leftTerm ∧ ReadsTerm type right rightTerm ∧
      NormalEq leftTerm rightTerm
-- ANCHOR_END: ValuesAgree

/-- The type equation in `eq-conversion` evaluates `A` and `B` in the same
    lexical environment and compares their type read-backs. -/
def DefinitionalTypeEq (env : Environment n m) (left right : Term m) : Prop :=
  ∃ leftValue rightValue,
    Evaluates env left leftValue ∧ Evaluates env right rightValue ∧ TypesAgree leftValue rightValue

/-- The term equation in `eq-conversion` compares `readTerm_Γ(A, v)` and
    `readTerm_Γ(A, w)`, where `v` and `w` are the values of the two operands
    in `env` and `A` is the supplied semantic type. -/
def DefinitionalEq (env : Environment n m) (type : Value n) (left right : Term m) : Prop :=
  ∃ leftValue rightValue,
    Evaluates env left leftValue ∧ Evaluates env right rightValue ∧ ValuesAgree type leftValue rightValue

end Conversion

end Tartlet.Semantics
