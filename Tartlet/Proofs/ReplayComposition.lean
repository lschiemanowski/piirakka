import Tartlet.Proofs.Reevaluation

/-!
# Factoring a semantic replay through a captured environment

A closure can be evaluated with its saved arguments, and then its
ambient context can be substituted. If the direct replay using the
substituted saved arguments is known, the same result is a replay of
the value obtained in the original environment.
-/

namespace Tartlet.Semantics

mutual
  theorem Value.Reevaluates.factor {first : Environment n slots} {direct : Environment m slots}
      {outer : Environment m n} (run : Value.Reevaluates first source original)
      (revised : Value.Reevaluates direct source result)
      (slotsReplay : Environment.Reevaluates outer first direct) :
      Value.Reevaluates outer original result :=
    match run with
    | .universe => by cases revised; exact .universe
    | .nat => by cases revised; exact .nat
    | .zero => by cases revised; exact .zero
    | .atom => by cases revised; exact .atom
    | .quote => by cases revised; exact .quote
    | .trivial => by cases revised; exact .trivial
    | .sole => by cases revised; exact .sole
    | .absurd => by cases revised; exact .absurd
    | .same => by cases revised; exact .same
    | .pi domain codomain => by
      cases revised with
      | pi left right => exact .pi (domain.factor left slotsReplay) (codomain.factor right slotsReplay)
    | .sigma domain codomain => by
      cases revised with
      | sigma left right => exact .sigma (domain.factor left slotsReplay) (codomain.factor right slotsReplay)
    | .lam body => by
      cases revised with
      | lam other => exact .lam (body.factor other slotsReplay)
    | .pair head tail => by
      cases revised with
      | pair left right => exact .pair (head.factor left slotsReplay) (tail.factor right slotsReplay)
    | .add1 predecessor => by
      cases revised with
      | add1 other => exact .add1 (predecessor.factor other slotsReplay)
    | .eq type left right => by
      cases revised with
      | eq other lhs rhs =>
        exact .eq (type.factor other slotsReplay) (left.factor lhs slotsReplay)
          (right.factor rhs slotsReplay)
    | .neutral head => by
      cases revised with
      | neutral other => exact head.factor other slotsReplay
  termination_by structural run

  theorem Closure.Reevaluates.factor {first : Environment n slots} {direct : Environment m slots}
      {outer : Environment m n} (run : Closure.Reevaluates first source original)
      (revised : Closure.Reevaluates direct source result)
      (slotsReplay : Environment.Reevaluates outer first direct) :
      Closure.Reevaluates outer original result :=
    match run with
    | .syntax saved => by
      cases revised with
      | «syntax» other => exact .syntax (saved.factor other slotsReplay)
  termination_by structural run

  theorem Environment.Reevaluates.factor {first : Environment n slots} {direct : Environment m slots}
      {outer : Environment m n} {source : Environment slots count}
      (run : Environment.Reevaluates first source original)
      (revised : Environment.Reevaluates direct source result)
      (slotsReplay : Environment.Reevaluates outer first direct) :
      Environment.Reevaluates outer original result :=
    match count, source, original, run with
    | _, _, _, .empty => by cases revised; exact .empty
    | _, _, _, .extend saved value => by
      cases revised with
      | extend other revisedValue =>
        exact .extend (saved.factor other slotsReplay) (value.factor revisedValue slotsReplay)
  termination_by structural run

  theorem Neutral.Resumes.factor {first : Environment n slots} {direct : Environment m slots}
      {outer : Environment m n} (run : Neutral.Resumes first source original)
      (revised : Neutral.Resumes direct source result)
      (slotsReplay : Environment.Reevaluates outer first direct) :
      Value.Reevaluates outer original result :=
    match run with
    | .var slot => by cases revised; exact slotsReplay.lookup slot
    | .app function argument applied => by
      cases revised with
      | app otherFn otherArg otherRun =>
        exact applied.reevaluates otherRun (function.factor otherFn slotsReplay) (argument.factor otherArg slotsReplay)
    | .car pair projected => by
      cases revised with
      | car other otherProjection => exact projected.reevaluates otherProjection (pair.factor other slotsReplay)
    | .cdr pair projected => by
      cases revised with
      | cdr other otherProjection => exact projected.reevaluates otherProjection (pair.factor other slotsReplay)
    | .indNat target motive base step inducted => by
      cases revised with
      | indNat otherTarget otherMotive otherBase otherStep otherInducted =>
        exact inducted.reevaluates otherInducted (target.factor otherTarget slotsReplay)
          (motive.factor otherMotive slotsReplay) (base.factor otherBase slotsReplay) (step.factor otherStep slotsReplay)
    | .replace proof motive base transported => by
      cases revised with
      | replace otherProof otherMotive otherBase otherTransported =>
        exact transported.reevaluates otherTransported (proof.factor otherProof slotsReplay)
          (motive.factor otherMotive slotsReplay) (base.factor otherBase slotsReplay)
    | .indAbsurd target type => by
      cases revised with
      | indAbsurd otherTarget otherType =>
        have targets := target.factor otherTarget slotsReplay
        cases targets with
        | neutral resumed => exact .neutral (.indAbsurd resumed (type.factor otherType slotsReplay))
  termination_by structural run
end

end Tartlet.Semantics
