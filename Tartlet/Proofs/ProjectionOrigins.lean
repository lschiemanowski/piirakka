import Tartlet.Proofs.RuntimeOrigins

/-!
# Origins of projected values

Projecting a pair recovers the corresponding field and its origin.
Projecting a neutral extends its blocked computation at the stored
type. The caller's type can be convertible to the stored type.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

theorem RuntimeOrigin.projectFirst {context : SemanticContext n} {A p value : Value n}
    (origin : RuntimeOrigin context (.sigma A C) p) (type : StableType context (.sigma A C))
    (projected : ProjectsFirst p value) :
    RuntimeOrigin context A value := by
  cases projected with
  | pair =>
    obtain ⟨_, _, _, storedType, cast, _, first, _⟩ := origin.pairView
    exact .converted first (StableType.sigmaDomain storedType) (StableType.sigmaDomain type)
      (DiagonalTypeComparison.sigmaDomain storedType type cast)
  | neutral =>
    obtain ⟨⟨spine, storedType, cast⟩, stable, replay, saved⟩ := origin.neutralView
    have value := replay.value
    cases replay.type with
    | sigma domain _ =>
      exact .converted (.neutral (.car spine stable) (StableOperand.projectFirst stable .neutral)
        ⟨domain, ProjectsFirst.reevaluates .neutral .neutral value⟩ (.car saved))
        (StableType.sigmaDomain storedType) (StableType.sigmaDomain type)
        (DiagonalTypeComparison.sigmaDomain storedType type cast)

private theorem DiagonalTypeComparison.sigmaFiberSame {context : SemanticContext n}
    {A D a X Y : Value n} {C E : Closure n}
    (stored : StableType context (.sigma D E)) (expected : StableType context (.sigma A C))
    (cast : DiagonalTypeComparison context context (.sigma D E) (.sigma A C))
    (atStored : StableOperand context D a) (atExpected : StableOperand context A a)
    (storedFiber : AppliesClosure E a X) (expectedFiber : AppliesClosure C a Y) :
    DiagonalTypeComparison context context X Y :=
  DiagonalTypeComparison.sigmaFiber stored expected cast atStored atExpected
    (DiagonalValueComparison.same_replay atStored (DiagonalTypeComparison.sigmaDomain stored expected cast)
      (fun first second => first.deterministic second)) storedFiber expectedFiber

theorem RuntimeOrigin.projectSecond {context : SemanticContext n} {A p a B value : Value n}
    (origin : RuntimeOrigin context (.sigma A C) p) (pair : StableOperand context (.sigma A C) p)
    (headRun : ProjectsFirst p a) (expectedFiber : AppliesClosure C a B)
    (projected : ProjectsSecond p value) :
    RuntimeOrigin context B value := by
  have first : StableOperand context A a := StableOperand.projectFirst pair headRun
  cases projected with
  | pair =>
    cases headRun
    obtain ⟨D, _, _, stored, cast, storedFiber, _, second⟩ := origin.pairView
    have type : StableType context (.sigma A C) := StableOperand.type pair
    have atStored : StableOperand context D a :=
      StableOperand.convert first (StableType.sigmaDomain stored)
        (DiagonalTypeComparison.symm (DiagonalTypeComparison.sigmaDomain stored type cast))
    exact .converted second (StableType.sigmaFiber stored atStored storedFiber)
      (StableType.sigmaFiber type first expectedFiber) (DiagonalTypeComparison.sigmaFiberSame
        stored type cast atStored first storedFiber expectedFiber)
  | neutral storedFiber =>
    cases headRun
    obtain ⟨⟨spine, stored, cast⟩, headStable, replay, saved⟩ := origin.neutralView
    obtain ⟨storedArg, member⟩ := StableOperand.sigmaFields headStable .neutral storedFiber (.neutral storedFiber)
    have type : StableType context (.sigma A C) := StableOperand.type pair
    have value := replay.value
    cases replay.type with
    | sigma _ closure =>
      have firstReplay := ProjectsFirst.reevaluates .neutral .neutral value
      exact .converted (.neutral (.cdr spine headStable storedFiber) member
        ⟨storedFiber.reevaluates storedFiber (.lam closure) firstReplay,
          ProjectsSecond.reevaluates (.neutral storedFiber) (.neutral storedFiber) value⟩ (.cdr saved))
        (StableOperand.type member) (StableType.sigmaFiber type first expectedFiber)
        (DiagonalTypeComparison.sigmaFiberSame stored type cast storedArg first storedFiber expectedFiber)

end Tartlet.Proofs
