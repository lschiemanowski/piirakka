import Tartlet.Proofs.ReadBackRechecking

/-!
# Reconstructing dependent annotations and terms

Reforming a domain can give it a new closure representation. The
codomain and dependent fields therefore recheck at the revised types.
Paired read-back relates the original result to the revised one.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

theorem ReformedReadBackAt.terminal {context : SemanticContext n} {A : Value n} {normal : Term n}
    (origin : TerminalOrigin (.universe level) A) (read : ReadsType A normal) :
    ReformedReadBackAt context normal level A A := by
  cases origin <;> cases read
  · exact ⟨.nat, .type .nat .nat, Conversion.TypesAgree.refl .nat⟩
  · exact ⟨.atom, .type .atom .atom, Conversion.TypesAgree.refl .atom⟩
  · exact ⟨.trivial, .type .trivial .trivial, Conversion.TypesAgree.refl .trivial⟩
  · exact ⟨.absurd, .type .absurd .absurd, Conversion.TypesAgree.refl .absurd⟩
  · exact ⟨_, .type (.universe _) (.universe _), Conversion.TypesAgree.refl (.universe _)⟩

theorem ReformedReadBackAt.pi {context : SemanticContext n} {A D : Value n}
    (domain : ReformedReadBackAt context domainTerm i A D)
    (opened : AppliesClosure closure.weaken A.freshNeutral B)
    (body : ReformedReadBackAt (context.bind D) codomainTerm j B revisedBody) :
    ∃ revised, ReformedReadBackAt context (.pi domainTerm codomainTerm) (max i j) (.pi A closure) revised := by
  obtain ⟨domainElaboration, domainTyping, domainAgreement⟩ := domain
  obtain ⟨bodyElaboration, bodyTyping, bodyAgreement⟩ := body
  obtain ⟨_, _, oldDomain, newDomain, equalDomains⟩ := domainAgreement
  obtain ⟨_, _, oldBody, newBody, equalBodies⟩ := bodyAgreement
  exact ⟨.pi D (.syntax context.values bodyElaboration), .pi domainElaboration bodyElaboration,
    .type (.pi domainTyping bodyTyping) (.pi _ domainTyping.evaluates),
    _, _, .pi oldDomain opened oldBody, .pi newDomain (.beta bodyTyping.evaluates) newBody,
    NormalEq.pi equalDomains equalBodies⟩

theorem ReformedReadBackAt.sigma {context : SemanticContext n} {A D : Value n}
    (domain : ReformedReadBackAt context domainTerm i A D)
    (opened : AppliesClosure closure.weaken A.freshNeutral B)
    (body : ReformedReadBackAt (context.bind D) codomainTerm j B revisedBody) :
    ∃ revised, ReformedReadBackAt context (.sigma domainTerm codomainTerm) (max i j) (.sigma A closure) revised := by
  obtain ⟨domainElaboration, domainTyping, domainAgreement⟩ := domain
  obtain ⟨bodyElaboration, bodyTyping, bodyAgreement⟩ := body
  obtain ⟨_, _, oldDomain, newDomain, equalDomains⟩ := domainAgreement
  obtain ⟨_, _, oldBody, newBody, equalBodies⟩ := bodyAgreement
  exact ⟨.sigma D (.syntax context.values bodyElaboration), .sigma domainElaboration bodyElaboration,
    .type (.sigma domainTyping bodyTyping) (.sigma _ domainTyping.evaluates),
    _, _, .sigma oldDomain opened oldBody, .sigma newDomain (.beta bodyTyping.evaluates) newBody,
    NormalEq.sigma equalDomains equalBodies⟩

theorem ReformedReadBackAt.equality {context : SemanticContext n} {A D a b : Value n}
    (carrier : ReformedReadBackAt context typeTerm level A D) (first : RecheckedReadBack context left A D a)
    (last : RecheckedReadBack context right A D b) :
    ∃ revised, ReformedReadBackAt context (.eq typeTerm left right) level (.eq A a b) revised := by
  obtain ⟨carrierTerm, carrierTyping, carrierAgreement⟩ := carrier
  obtain ⟨leftTerm, revisedLeft, leftTyping, leftEvaluation, leftAgreement⟩ := first
  obtain ⟨rightTerm, revisedRight, rightTyping, rightEvaluation, rightAgreement⟩ := last
  obtain ⟨_, _, oldCarrier, newCarrier, equalCarriers⟩ := carrierAgreement
  obtain ⟨_, _, oldLeft, newLeft, equalLeft⟩ := leftAgreement
  obtain ⟨_, _, oldRight, newRight, equalRight⟩ := rightAgreement
  exact ⟨.eq D revisedLeft revisedRight, .eq carrierTerm leftTerm rightTerm,
    .type (.eq carrierTyping leftTyping rightTyping) (.eq carrierTyping.evaluates leftEvaluation rightEvaluation),
    _, _, .eq oldCarrier oldLeft oldRight, .eq newCarrier newLeft newRight,
    NormalEq.eq equalCarriers equalLeft equalRight⟩

theorem RecheckedReadBack.code {context : SemanticContext n} {original revised : Value n}
    (typed : FormsType context term.eraseLevels elaborated revised expectedLevel)
    (agreement : Conversion.TypesAgree original revised) :
    RecheckedReadBack context term (.universe originalLevel) (.universe expectedLevel) original := by
  cases typed with
  | type synthesized evaluated =>
    obtain ⟨_, _, left, right, equal⟩ := agreement
    exact ⟨elaborated, revised, .conv synthesized (Conversion.TypesAgree.refl (.universe expectedLevel)),
      evaluated, _, _, .universe originalLevel left, .universe expectedLevel right, equal⟩

theorem RecheckedReadBack.lambda {context : SemanticContext n} {A D f : Value n}
    (originalType : AppliesClosure C.weaken A.freshNeutral B)
    (originalBody : Applies f.weaken A.freshNeutral value)
    (revisedType : AppliesClosure E.weaken D.freshNeutral revisedBody)
    (body : RecheckedReadBack (context.bind D) normal B revisedBody value) :
    RecheckedReadBack context (.lam normal) (.pi A C) (.pi D E) f := by
  obtain ⟨term, output, typing, evaluated, _, _, left, right, same⟩ := body
  exact ⟨.lam term, .lam (.syntax context.values term), .lam revisedType typing, .lam term,
    _, _, .lam originalType originalBody left, .lam revisedType (.beta evaluated) right, NormalEq.lam same⟩

theorem RecheckedReadBack.pair {context : SemanticContext n} {A D B G p a b a' : Value n}
    (first : ProjectsFirst p a) (atFirst : AppliesClosure C a B) (second : ProjectsSecond p b)
    (firstTyping : Checks context firstNormal.eraseLevels D firstTerm)
    (firstEval : Evaluates context.values firstTerm a')
    (firstAgreement : RelatedReadBack A D a a')
    (revisedFiber : AppliesClosure E a' G)
    (tail : RecheckedReadBack context secondNormal B G b) :
    RecheckedReadBack context (.cons firstNormal secondNormal) (.sigma A C) (.sigma D E) p := by
  obtain ⟨_, _, oldFirst, newFirst, equalFirst⟩ := firstAgreement
  obtain ⟨secondTerm, b', secondTyping, secondEval, _, _, oldSecond, newSecond, equalSecond⟩ := tail
  exact ⟨.cons firstTerm secondTerm, .pair a' b', .cons firstTyping firstEval revisedFiber secondTyping,
    .cons firstEval secondEval, _, _, .pair first atFirst second oldFirst oldSecond,
    .pair .pair revisedFiber .pair newFirst newSecond, NormalEq.cons equalFirst equalSecond⟩

/-- Once both elaborations are tracked, agreement of their read-backs
    supplies the comparison used by subsequent dependent applications. -/
theorem TrackedOperand.compareReadBack {source target : SemanticContext n} {A B a b : Value n}
    (left : TrackedOperand source A a) (right : TrackedOperand target B b)
    (first : ContextComputation source) (second : ContextComputation target)
    (bindings : BindingComparison source target) (types : DiagonalTypeComparison source target A B)
    (agreement : RelatedReadBack A B a b) : DiagonalValueComparison source target A B a b := by
  obtain ⟨_, _, readLeft, readRight, same⟩ := agreement
  exact readLeft.compares readRight same left.stable right.stable types bindings
    (QuotedComparisons.of_spineOrigins (QuotedSpineOrigins.ofEvidence ⟨first, left⟩)
      (QuotedSpineOrigins.ofEvidence ⟨second, right⟩))

end Tartlet.Proofs
