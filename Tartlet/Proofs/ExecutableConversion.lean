import Tartlet.Implementation.Conversion
import Tartlet.Semantics.Conversion
import Tartlet.Proofs.ExecutableReadBack

namespace Tartlet.Implementation

open Tartlet.Semantics

theorem compareForms_spec (left right : Expr n) :
    compareForms left right = true ↔ sameNormalStructure left right := by
  fun_induction compareForms left right <;>
    simp [sameNormalStructure, and_assoc, *]

theorem compareNormal_spec (left right : Term n) :
    compareNormal left right = true ↔ NormalEq left right :=
  compareForms_spec left.eraseLevels right.eraseLevels

theorem compareTypes_complete (agreement : Conversion.TypesAgree left right) :
    (compareTypes left right).Returns () := by
  obtain ⟨leftTerm, rightTerm, leftRead, rightRead, equal⟩ := agreement
  unfold compareTypes
  rw [Computation.bind_of_returns (readType_complete leftRead),
    Computation.bind_of_returns (readType_complete rightRead)]
  simp [(compareNormal_spec leftTerm rightTerm).mpr equal]

theorem compareValues_complete (agreement : Conversion.ValuesAgree type left right) :
    (compareValues type left right).Returns () := by
  obtain ⟨leftTerm, rightTerm, leftRead, rightRead, equal⟩ := agreement
  unfold compareValues
  rw [Computation.bind_of_returns (readTerm_complete leftRead),
    Computation.bind_of_returns (readTerm_complete rightRead)]
  simp [(compareNormal_spec leftTerm rightTerm).mpr equal]

theorem compareTypes_sound (run : (compareTypes left right).Returns ()) :
    Conversion.TypesAgree left right := by
  unfold compareTypes at run
  simp only [Computation.bind_returns] at run
  obtain ⟨leftTerm, leftRead, rightTerm, rightRead, compared⟩ := run
  refine ⟨leftTerm, rightTerm, readType_sound leftRead, readType_sound rightRead,
    (compareNormal_spec leftTerm rightTerm).mp ?_⟩
  split at compared
  · assumption
  · exact False.elim (Computation.throw_returns compared)

theorem compareValues_sound (run : (compareValues type left right).Returns ()) :
    Conversion.ValuesAgree type left right := by
  unfold compareValues at run
  simp only [Computation.bind_returns] at run
  obtain ⟨leftTerm, leftRead, rightTerm, rightRead, compared⟩ := run
  refine ⟨leftTerm, rightTerm, readTerm_sound leftRead, readTerm_sound rightRead,
    (compareNormal_spec leftTerm rightTerm).mp ?_⟩
  split at compared
  · assumption
  · exact False.elim (Computation.throw_returns compared)

end Tartlet.Implementation
