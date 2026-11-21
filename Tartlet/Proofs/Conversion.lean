import Tartlet.Proofs.ReadBack
import Tartlet.Semantics.Conversion

namespace Tartlet.Semantics

private theorem absurd_of_rename {type : Expr n} {ρ : Renaming n m}
    (equal : type.rename ρ = .absurd) : type = .absurd := by
  cases type <;> simp [Syntax.rename] at equal ⊢

/-- A canonical representative for the normal-form comparison. An
    annotation at `Absurd` keeps its type and forgets its body. -/
private def eraseAbsurdBodies (term : Expr n) : Expr n :=
  match term with
  | .the type body => .the (eraseAbsurdBodies type) (if type = .absurd then .sole else eraseAbsurdBodies body)
  | .pi a b => .pi (eraseAbsurdBodies a) (eraseAbsurdBodies b)
  | .lam a => .lam (eraseAbsurdBodies a)
  | .app a b => .app (eraseAbsurdBodies a) (eraseAbsurdBodies b)
  | .sigma a b => .sigma (eraseAbsurdBodies a) (eraseAbsurdBodies b)
  | .cons a b => .cons (eraseAbsurdBodies a) (eraseAbsurdBodies b)
  | .car a => .car (eraseAbsurdBodies a)
  | .cdr a => .cdr (eraseAbsurdBodies a)
  | .add1 a => .add1 (eraseAbsurdBodies a)
  | .indNat t m b s _ => .indNat (eraseAbsurdBodies t) (eraseAbsurdBodies m) (eraseAbsurdBodies b) (eraseAbsurdBodies s)
  | .eq a b c => .eq (eraseAbsurdBodies a) (eraseAbsurdBodies b) (eraseAbsurdBodies c)
  | .replace a b c _ => .replace (eraseAbsurdBodies a) (eraseAbsurdBodies b) (eraseAbsurdBodies c)
  | .indAbsurd a b _ => .indAbsurd (eraseAbsurdBodies a) (eraseAbsurdBodies b)
  | term => term
termination_by structural term

private theorem eraseAbsurdBodies_eq_absurd (term : Expr n) : eraseAbsurdBodies term = .absurd ↔ term = .absurd := by
  cases term <;> simp [eraseAbsurdBodies]

set_option maxHeartbeats 1000000 in
private theorem eraseAbsurdBodies_spec {left right : Expr n} :
    sameNormalStructure left right ↔ eraseAbsurdBodies left = eraseAbsurdBodies right := by
  fun_induction sameNormalStructure left right <;> try solve | simp [eraseAbsurdBodies, *]
  case case5 =>
    rename_i a t b u notBoth types bodies
    simp only [types, bodies, eraseAbsurdBodies, Syntax.the.injEq]
    apply and_congr_right
    intro sameType
    have eitherAbsurd : a = .absurd ↔ b = .absurd := by
      rw [← eraseAbsurdBodies_eq_absurd a, ← eraseAbsurdBodies_eq_absurd b, sameType]
    have notA : a ≠ .absurd := fun ha => notBoth ha (eitherAbsurd.mp ha)
    have notB : b ≠ .absurd := fun hb => notBoth (eitherAbsurd.mpr hb) hb
    simp [notA, notB]
  case case25 =>
    rename_i left right _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    refine ⟨False.elim, ?_⟩
    intro equal
    cases left <;> cases right <;> simp [eraseAbsurdBodies] at equal <;> solve_by_elim

theorem sameNormalStructure_symm {left right : Expr n} (agree : sameNormalStructure left right) :
    sameNormalStructure right left :=
  eraseAbsurdBodies_spec.mpr (eraseAbsurdBodies_spec.mp agree).symm

theorem sameNormalStructure_trans {left middle right : Expr n} (first : sameNormalStructure left middle)
    (second : sameNormalStructure middle right) : sameNormalStructure left right :=
  eraseAbsurdBodies_spec.mpr ((eraseAbsurdBodies_spec.mp first).trans (eraseAbsurdBodies_spec.mp second))

theorem sameNormalStructure_rename {left right : Expr n} (agree : sameNormalStructure left right)
    (ρ : Renaming n m) : sameNormalStructure (left.rename ρ) (right.rename ρ) := by
  revert m
  fun_induction sameNormalStructure left right <;> intros <;>
    try simp_all [sameNormalStructure, Syntax.rename]
  case case5 =>
    rw [sameNormalStructure.eq_5]
    · constructor <;> apply_assumption
    · intro ha hb
      exact (by assumption : _ = Syntax.absurd → _ = Syntax.absurd → False)
        (absurd_of_rename ha) (absurd_of_rename hb)

theorem NormalEq.symm {left right : Term n} (agree : NormalEq left right) :
    NormalEq right left :=
  sameNormalStructure_symm agree

theorem NormalEq.trans {left middle right : Term n} (first : NormalEq left middle)
    (second : NormalEq middle right) : NormalEq left right :=
  sameNormalStructure_trans first second

theorem NormalEq.rename {left right : Term n} (agree : NormalEq left right)
    (ρ : Renaming n m) : NormalEq (left.rename ρ) (right.rename ρ) := by
  simpa only [NormalEq, Syntax.eraseLevels_rename] using sameNormalStructure_rename agree ρ

private theorem eraseAbsurdBodies_rename (term : Expr n) (ρ : Renaming n m) :
    eraseAbsurdBodies (term.rename ρ) = (eraseAbsurdBodies term).rename ρ := by
  induction term generalizing m <;> simp [Syntax.rename, eraseAbsurdBodies, *]
  case the type body ihType ihBody =>
    by_cases absurd : type = .absurd
    · subst type
      rfl
    · have renamed : type.rename ρ ≠ .absurd := fun same => absurd (absurd_of_rename same)
      simp [absurd, renamed]

theorem NormalEq.beforeRename {left right : Term n} {ρ : Renaming n m}
    (injective : Function.Injective ρ) (agree : NormalEq (left.rename ρ) (right.rename ρ)) :
    NormalEq left right := by
  have same := eraseAbsurdBodies_spec.mp agree
  rw [Syntax.eraseLevels_rename, Syntax.eraseLevels_rename, eraseAbsurdBodies_rename, eraseAbsurdBodies_rename] at same
  exact eraseAbsurdBodies_spec.mpr (Syntax.rename_injective injective same)

theorem Conversion.TypesAgree.symm {left right : Value n} (agree : Conversion.TypesAgree left right) :
    Conversion.TypesAgree right left := by
  obtain ⟨leftTerm, rightTerm, leftRead, rightRead, equal⟩ := agree
  exact ⟨rightTerm, leftTerm, rightRead, leftRead, equal.symm⟩

theorem Conversion.TypesAgree.rename {left right : Value n} (agree : Conversion.TypesAgree left right)
    (ρ : Renaming n m) : Conversion.TypesAgree (left.rename ρ) (right.rename ρ) := by
  obtain ⟨_, _, leftRead, rightRead, equal⟩ := agree
  exact ⟨_, _, leftRead.rename ρ, rightRead.rename ρ, equal.rename ρ⟩

theorem sameNormalStructure_refl (term : Expr n) :
    sameNormalStructure term term :=
  eraseAbsurdBodies_spec.mpr rfl

theorem NormalEq.refl (term : Term n) : NormalEq term term :=
  sameNormalStructure_refl term.eraseLevels

theorem Conversion.TypesAgree.refl {type : Value n} (read : ReadsType type term) :
    Conversion.TypesAgree type type :=
  ⟨term, term, read, read, NormalEq.refl term⟩

theorem NormalEq.the {type otherType body otherBody : Term n}
    (types : NormalEq type otherType) (bodies : NormalEq body otherBody) :
    NormalEq (.the type body) (.the otherType otherBody) := by
  change sameNormalStructure (.the type.eraseLevels body.eraseLevels) (.the otherType.eraseLevels otherBody.eraseLevels)
  by_cases absurd : type.eraseLevels = .absurd ∧ otherType.eraseLevels = .absurd
  · rw [absurd.1, absurd.2]
    exact True.intro
  · rw [sameNormalStructure.eq_5]
    · exact ⟨types, bodies⟩
    · exact fun first second => absurd ⟨first, second⟩

theorem NormalEq.app {function otherFunction argument otherArgument : Term n}
    (functions : NormalEq function otherFunction) (arguments : NormalEq argument otherArgument) :
    NormalEq (.app function argument) (.app otherFunction otherArgument) := by
  simpa only [NormalEq, Syntax.eraseLevels, sameNormalStructure] using
    And.intro functions arguments

theorem NormalEq.lam {body otherBody : Term (n + 1)} (bodies : NormalEq body otherBody) :
    NormalEq (.lam body) (.lam otherBody) := by
  simpa only [NormalEq, Syntax.eraseLevels, sameNormalStructure] using bodies

theorem NormalEq.pi {domain otherDomain : Term n} {codomain otherCodomain : Term (n + 1)}
    (domains : NormalEq domain otherDomain) (codomains : NormalEq codomain otherCodomain) :
    NormalEq (.pi domain codomain) (.pi otherDomain otherCodomain) := by
  simpa only [NormalEq, Syntax.eraseLevels, sameNormalStructure] using
    And.intro domains codomains

theorem NormalEq.sigma {domain otherDomain : Term n} {codomain otherCodomain : Term (n + 1)}
    (domains : NormalEq domain otherDomain) (codomains : NormalEq codomain otherCodomain) :
    NormalEq (.sigma domain codomain) (.sigma otherDomain otherCodomain) := by
  simpa only [NormalEq, Syntax.eraseLevels, sameNormalStructure] using
    And.intro domains codomains

theorem NormalEq.cons {first otherFirst second otherSecond : Term n}
    (firsts : NormalEq first otherFirst) (seconds : NormalEq second otherSecond) :
    NormalEq (.cons first second) (.cons otherFirst otherSecond) := by
  simpa only [NormalEq, Syntax.eraseLevels, sameNormalStructure] using And.intro firsts seconds

theorem NormalEq.car {pair otherPair : Term n} (equal : NormalEq pair otherPair) :
    NormalEq (.car pair) (.car otherPair) := by
  simpa only [NormalEq, Syntax.eraseLevels, sameNormalStructure] using equal

theorem NormalEq.cdr {pair otherPair : Term n} (equal : NormalEq pair otherPair) :
    NormalEq (.cdr pair) (.cdr otherPair) := by
  simpa only [NormalEq, Syntax.eraseLevels, sameNormalStructure] using equal

theorem NormalEq.eq {A B a b c d : Term n}
    (carriers : NormalEq A B) (initial : NormalEq a c) (final : NormalEq b d) :
    NormalEq (.eq A a b) (.eq B c d) :=
  ⟨carriers, initial, final⟩

theorem NormalEq.replace {p q F G a b : Term n} {i j : Nat}
    (proofs : NormalEq p q) (motives : NormalEq F G) (bases : NormalEq a b) :
    NormalEq (.replace p F a i) (.replace q G b j) :=
  ⟨proofs, motives, bases⟩

theorem NormalEq.indAbsurd {p q A B : Term n} {i j : Nat}
    (proofs : NormalEq p q) (types : NormalEq A B) :
    NormalEq (.indAbsurd p A i) (.indAbsurd q B j) :=
  ⟨proofs, types⟩

theorem NormalEq.absurdAnnotation (left right : Term n) :
    NormalEq (.the .absurd left) (.the .absurd right) :=
  trivial

theorem Conversion.TypesAgree.trans {left middle right : Value n} (first : Conversion.TypesAgree left middle)
    (second : Conversion.TypesAgree middle right) : Conversion.TypesAgree left right := by
  obtain ⟨_, _, leftRead, firstMiddle, firstEqual⟩ := first
  obtain ⟨_, _, secondMiddle, rightRead, secondEqual⟩ := second
  cases firstMiddle.deterministic secondMiddle
  exact ⟨_, _, leftRead, rightRead, firstEqual.trans secondEqual⟩

end Tartlet.Semantics
