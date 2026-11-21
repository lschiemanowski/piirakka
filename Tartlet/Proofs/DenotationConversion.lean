import Tartlet.Proofs.TypeValidity

/-!
# Exact denotation under conversion

A conversion between types in one universe can be expressed as
transport along reflexivity. Evaluation returns the original argument,
preserving its exact closure and saved slots.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

theorem _root_.Tartlet.Semantics.Denotes.convertAtUniverse {context : SemanticContext n} {A B a : Value n}
    (first : Denotes context (.universe level) A) (second : Denotes context (.universe level) B)
    (agrees : Conversion.TypesAgree A B) (argument : Denotes context A a) :
    Denotes context B a := by
  let afterFirst := SemanticContext.empty.bind (.universe level)
  let afterSecond := afterFirst.bind (.universe level)
  let identityType : Value 2 := .eq (.universe level) (.neutral (.universe level) (.var 1))
    (.neutral (.universe level) (.var 0))
  let afterProof := afterSecond.bind identityType
  let lexical := afterProof.bind (.neutral (.universe level) (.var 2))
  have formFirst : FormsType SemanticContext.empty (.universe level) (.universe level)
      (.universe level) (level + 1) := .type (.universe level) (.universe level)
  have formSecond : FormsType afterFirst (.universe level) (.universe level)
      (.universe level) (level + 1) := .type (.universe level) (.universe level)
  have carrier : FormsType afterSecond (.universe level) (.universe level) (.universe level) (level + 1) :=
    .type (.universe level) (.universe level)
  have sortEq := Conversion.TypesAgree.refl (ReadsType.universe (n := 2) level)
  have formProof : FormsType afterSecond (.eq (.universe level) (.var 1) (.var 0))
      (.eq (.universe level) (.var 1) (.var 0)) identityType (level + 1) :=
    .type (.eq carrier (.conv (.var 1) sortEq) (.conv (.var 0) sortEq)) (.eq (.universe level) (.var 1) (.var 0))
  have formArgument : FormsType afterProof (.var 2) (.var 2) (.neutral (.universe level) (.var 2)) level :=
    .type (.var 2) (.var 2)
  let telescope : Context 4 :=
    .bind (.bind (.bind (.bind .empty (.universe level)) (.universe level))
      (.eq (.universe level) (.var 1) (.var 0))) (.var 2)
  have wellFormed : Context.WellFormed telescope lexical :=
    .bind (.bind (.bind (.bind .empty formFirst) formSecond) formProof) formArgument
  obtain ⟨_, _, leftRead, rightRead, same⟩ := agrees
  have eqProof : Denotes context (.eq (.universe level) A B) .same :=
    .checked (.same ⟨_, _, .universe level leftRead, .universe level rightRead, same⟩) .same
  have captured : Instantiates context telescope (.extend (.extend (.extend (.extend .empty A) B) .same) a) :=
    .bind (.bind (.bind (.bind .empty (.universe level) first) (.universe level) second)
      (.eq (.universe level) (.var 1) (.var 0)) eqProof) (.var 2) argument
  let resultType : Value 4 := .neutral (.universe level) (.var 2)
  have formResult : FormsType lexical (.var 2) (.var 2) resultType level := .type (.var 2) (.var 2)
  have motive : FormsFamily lexical (.lam (.var 0)) (.universe level) (.lam (.var 0))
      (.lam (.syntax lexical.values (.var 0))) level := .lam (.type (.var 0) (.var 0))
  have base : Checks lexical (.var 0) (.neutral (.universe level) (.var 3)) (.var 0) :=
    .conv (.var 0) (Conversion.TypesAgree.refl (.neutral (.var 3)))
  have transport : Synthesizes lexical (.replace (.var 1) (.lam (.var 0)) (.var 0))
      (.replace (.var 1) (.lam (.var 0)) (.var 0) level) resultType :=
    .replace (.var 1) motive (.beta (.var 0)) base (.beta (.var 0))
  exact .instantiated wellFormed captured formResult
    (.conv transport (Conversion.TypesAgree.refl (.neutral (.var 2)))) (.var 2)
    (.replace level (.var 1) (.lam _) (.var 0) .same)

private def parameter (level : Nat) : SemanticContext 1 :=
  SemanticContext.empty.bind (.universe level)

private def parameterCode (level : Nat) : Value 1 :=
  .neutral (.universe level) (.var 0)

private theorem parameterForms (level : Nat) :
    Context.WellFormed (.bind .empty (.universe level)) (parameter level) :=
  .bind .empty (.type (.universe level) (.universe level))

private def liftedType (A : Value n) (env : Environment n slots) (k : Nat) : Value n :=
  .sigma A (.syntax env (.universe (k + 1)))

private theorem liftForm {lexical : SemanticContext slots} {slot : Fin slots}
    (typed : lexical.types.lookup slot = .universe level) (bound : level ≤ k + 2) :
    FormsType lexical (.sigma (.var slot) (.universe (k + 1))) (.sigma (.var slot) (.universe (k + 1)))
      (liftedType (lexical.values.lookup slot) lexical.values k) (k + 2) := by
  have atSlot := Synthesizes.var (context := lexical) slot
  rw [typed] at atSlot
  have filled := Synthesizes.sigma (.type atSlot (.var slot))
    (.type (.universe (k + 1)) (.universe (k + 1)))
  rw [Nat.max_eq_right bound] at filled
  exact .type filled (.sigma _ (.var slot))

private theorem liftPair {context : SemanticContext n} {A a : Value n} (bound : level ≤ k + 2)
    (code : Denotes context (.universe level) A) (value : Denotes context A a) :
    Denotes context (.universe (k + 2)) (liftedType A (.extend (.extend .empty A) a) k) ∧
    Denotes context (liftedType A (.extend (.extend .empty A) a) k) (.pair a (.universe k)) := by
  let lexical := (parameter level).bind (parameterCode level)
  have wellFormed : Context.WellFormed (.bind (.bind .empty (.universe level)) (.var 0)) lexical :=
    .bind (parameterForms level) (.type (.var 0) (.var 0))
  have captured : Instantiates context (.bind (.bind .empty (.universe level)) (.var 0))
      (.extend (.extend .empty A) a) :=
    .bind (.bind .empty (.universe level) code) (.var 0) value
  have formed := liftForm (lexical := lexical) (slot := 1) rfl bound
  have run : Evaluates (.extend (.extend .empty A) a) (.sigma (.var 1) (.universe (k + 1)))
      (liftedType A (.extend (.extend .empty A) a) k) := .sigma _ (.var 1)
  have first : Checks lexical (.var 0) (lexical.values.lookup 1) (.var 0) :=
    .conv (.var 0) (Conversion.TypesAgree.refl (.neutral (.var 1)))
  have second : Checks lexical (.universe k) (.universe (k + 1)) (.universe k) :=
    .conv (.universe k) (Conversion.TypesAgree.refl (.universe (k + 1)))
  have checked : Checks lexical (.cons (.var 0) (.universe k))
      (liftedType (lexical.values.lookup 1) lexical.values k) (.cons (.var 0) (.universe k)) :=
    .cons first (.var 0) (.beta (.universe (k + 1))) second
  exact ⟨formed.denotesInInstantiation wellFormed captured run,
    .instantiated wellFormed captured formed checked run (.cons (.var 0) (.universe k))⟩

private theorem liftAndProject {context : SemanticContext n} {B a : Value n} (bound : level ≤ k + 2)
    (code : Denotes context (.universe level) B) :
    Denotes context (.universe (k + 2)) (liftedType B (.extend .empty B) k) ∧
    (Denotes context (liftedType B (.extend .empty B) k) (.pair a (.universe k)) → Denotes context B a) := by
  have captured := Instantiates.bind .empty (.universe level) code
  have formed := liftForm (lexical := parameter level) (slot := 0) rfl bound
  have run : Evaluates (.extend .empty B) (.sigma (.var 0) (.universe (k + 1)))
      (liftedType B (.extend .empty B) k) := .sigma _ (.var 0)
  refine ⟨formed.denotesInInstantiation (parameterForms level) captured run, ?_⟩
  intro pair
  let lexical := (parameter level).bind (liftedType (parameterCode level) (parameter level).values k)
  have wellFormed : Context.WellFormed (.bind (.bind .empty (.universe level)) (.sigma (.var 0) (.universe (k + 1))))
      lexical := .bind (parameterForms level) formed
  have result : FormsType lexical (.var 1) (.var 1) (parameterCode level).weaken level := .type (.var 1) (.var 1)
  have body : Checks lexical (.car (.var 0)) (parameterCode level).weaken (.car (.var 0)) :=
    .conv (.car (.var 0)) (Conversion.TypesAgree.refl (.neutral (.var 1)))
  exact .instantiated wellFormed (.bind captured run pair) result body (.var 1) (.car (.var 0) .pair)

/-- Two convertible types can be lifted into a common universe as
    Sigma types with a constant universe in the second field. Transport
    keeps the first field exactly, and projection recovers the argument. -/
theorem _root_.Tartlet.Semantics.Denotes.convert {context : SemanticContext n} {A B a : Value n}
    (first : Denotes context (.universe i) A) (second : Denotes context (.universe j) B)
    (agrees : Conversion.TypesAgree A B) (argument : Denotes context A a) : Denotes context B a := by
  let k := max i j
  have leftBound : i ≤ k + 2 := Nat.le_trans (Nat.le_max_left i j) (Nat.le_add_right k 2)
  have rightBound : j ≤ k + 2 := Nat.le_trans (Nat.le_max_right i j) (Nat.le_add_right k 2)
  obtain ⟨left, lifted⟩ := liftPair leftBound first argument
  obtain ⟨right, project⟩ := liftAndProject (a := a) rightBound second
  obtain ⟨_, _, leftRead, rightRead, same⟩ := agrees
  have compare : Conversion.TypesAgree (liftedType A (.extend (.extend .empty A) a) k)
      (liftedType B (.extend .empty B) k) :=
    ⟨_, _, .sigma leftRead (.beta (.universe (k + 1))) (.universe (k + 1)),
      .sigma rightRead (.beta (.universe (k + 1))) (.universe (k + 1)), ⟨same, rfl⟩⟩
  exact project (Denotes.convertAtUniverse left right compare lifted)

end Tartlet.Proofs
