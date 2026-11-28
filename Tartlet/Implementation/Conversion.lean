import Tartlet.Implementation.ReadBack

namespace Tartlet.Implementation

open Tartlet.Semantics

/-- Compare normal forms after elaboration metadata has been erased. -/
def compareForms (left right : Expr n) : Bool :=
  match left, right with
  | .var i, .var j => i == j
  | .universe i, .universe j => i == j
  | .quote a, .quote b => a == b
  -- The equation `(t : Absurd) ≃ (u : Absurd)` applies at every depth.
  | .the .absurd _, .the .absurd _ => true
  | .the a t, .the b u => compareForms a b && compareForms t u
  | .pi a b, .pi a' b' => compareForms a a' && compareForms b b'
  | .lam t, .lam u => compareForms t u
  | .app f a, .app g b => compareForms f g && compareForms a b
  | .sigma a b, .sigma a' b' => compareForms a a' && compareForms b b'
  | .cons a d, .cons a' d' => compareForms a a' && compareForms d d'
  | .car p, .car q | .cdr p, .cdr q | .add1 p, .add1 q => compareForms p q
  | .indNat t m b s _, .indNat t' m' b' s' _ =>
    compareForms t t' && compareForms m m' && compareForms b b' && compareForms s s'
  | .eq a t u, .eq b t' u' => compareForms a b && compareForms t t' && compareForms u u'
  | .replace p m b _, .replace p' m' b' _ =>
    compareForms p p' && compareForms m m' && compareForms b b'
  | .indAbsurd p a _, .indAbsurd q b _ => compareForms p q && compareForms a b
  | .nat, .nat | .zero, .zero | .same, .same | .trivial, .trivial
  | .sole, .sole | .absurd, .absurd | .atom, .atom => true
  | _, _ => false
termination_by structural left

-- ANCHOR: compareNormal
def compareNormal (left right : Term n) : Bool :=
  compareForms left.eraseLevels right.eraseLevels
-- ANCHOR_END: compareNormal

-- ANCHOR: compareTypes
def compareTypes (left right : Value n) : Computation Unit := do
  let left ← readType left
  let right ← readType right
  unless compareNormal left right do
    throw .conversion
-- ANCHOR_END: compareTypes

def compareValues (type left right : Value n) : Computation Unit := do
  let left ← readTerm type left
  let right ← readTerm type right
  unless compareNormal left right do
    throw .conversion

end Tartlet.Implementation
