import Tartlet.Proofs.CapturedElimination
import Tartlet.Proofs.MotiveValidity

/-!
# Motive validity in a typed capture

A motive checked in a lexical telescope can form its fiber at any
argument denoted at the replay of its domain. The proof reforms the
domain for the annotation and uses the original evaluation of the
motive, preserving its closure and saved slots.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

private theorem constantMotiveTypeCode {context : SemanticContext n} {domain : Value n}
    (code : Denotes context (.universe i) domain) (level : Nat) :
    Denotes context (.universe (max i (level + 1))) (.pi domain (.syntax (.extend .empty domain) (.universe level))) := by
  let lexical := SemanticContext.empty.bind (.universe i)
  have wellFormed : Context.WellFormed (.bind .empty (.universe i)) lexical :=
    .bind .empty (.type (.universe i) (.universe i))
  have domainForm : FormsType lexical (.var 0) (.var 0) (lexical.values.lookup 0) i := .type (.var 0) (.var 0)
  have formed := FormsType.type (.pi domainForm (.type (.universe level) (.universe level))) (.pi _ (.var 0))
  exact formed.denotesInInstantiation wellFormed (.bind .empty (.universe i) code) (.pi _ (.var 0))

theorem _root_.Tartlet.Semantics.FormsFamily.denotesInInstantiation
    {context : SemanticContext n} {lexical : SemanticContext slots} {env : Environment n slots}
    {D : Value slots} {A F : Value n}
    (family : FormsFamily lexical expression D term motive level)
    (wellFormed : Context.WellFormed telescope lexical) (captured : Instantiates context telescope env)
    (ambient : context.WellFormed) (expected : TrackedType lexical D) (support : D.Supported lexical.Reflected)
    (domainReplay : Value.Reevaluates env D A) (motiveRun : Evaluates env term F) :
    ∃ B i, Denotes context (.universe i) B ∧ Conversion.TypesAgree A B ∧
      Denotes context (.pi B (.syntax (.extend .empty B) (.universe level))) F := by
  obtain ⟨_, _, _, _, _, reformedDomain, formed, revised, comparison, replayed, domainRun, agrees⟩ :=
    Instantiates.reformedType captured wellFormed ambient expected
  cases domainReplay.deterministic replayed
  have tracked := wellFormed.tracked
  obtain ⟨_, reformed⟩ := family.retarget (TypingContextComparison.refl tracked) expected support revised
    (formed.evaluates.supported tracked.valueSupport) comparison
  have annotation := FormsType.type (.pi formed (.type (.universe level) (.universe level)))
    (.pi _ formed.evaluates)
  have checked := FormsFamily.checksFunctionInTrackedContext tracked reformed lexical.values
  have evaluation := Evaluates.pi (.universe level) domainRun
  have recorded := Denotes.instantiated wellFormed captured annotation checked evaluation motiveRun
  have oldType := annotation.denotesInInstantiation wellFormed captured evaluation
  have newDomain := formed.denotesInInstantiation wellFormed captured domainRun
  have newType := constantMotiveTypeCode newDomain level
  have ⟨_, domainNormal, _, readDomain, _⟩ := agrees
  have typesAgree : Conversion.TypesAgree
      (.pi reformedDomain (.syntax env (.universe level)))
      (.pi reformedDomain (.syntax (.extend .empty reformedDomain) (.universe level))) :=
    ⟨.pi domainNormal (.universe level), .pi domainNormal (.universe level),
      .pi readDomain (.beta (.universe level)) (.universe level),
      .pi readDomain (.beta (.universe level)) (.universe level), NormalEq.refl _⟩
  exact ⟨_, _, newDomain, agrees, Denotes.convert oldType newType typesAgree recorded⟩

theorem _root_.Tartlet.Semantics.FormsFamily.validFiberInInstantiation
    {context : SemanticContext n} {lexical : SemanticContext slots} {env : Environment n slots}
    {D : Value slots} {A a F : Value n}
    (family : FormsFamily lexical expression D term motive level)
    (wellFormed : Context.WellFormed telescope lexical) (captured : Instantiates context telescope env)
    (ambient : context.WellFormed) (expected : TrackedType lexical D) (support : D.Supported lexical.Reflected)
    (domainReplay : Value.Reevaluates env D A) (motiveRun : Evaluates env term F)
    (valid : ValidType context A) (argument : Denotes context A a) (applied : Applies F a result) :
    ValidType context result := by
  obtain ⟨_, _, domain, agrees, motive⟩ :=
    family.denotesInInstantiation wellFormed captured ambient expected support domainReplay motiveRun
  obtain ⟨_, oldDomain⟩ := valid.denotesUniverse
  exact validMotiveApplication_of_denotes domain motive (Denotes.convert oldDomain domain agrees argument) applied

theorem _root_.Tartlet.Semantics.FormsFamily.denotesNaturalMotiveInInstantiation
    {context : SemanticContext n} {lexical : SemanticContext slots} {env : Environment n slots} {F : Value n}
    (family : FormsFamily lexical expression .nat term motive level)
    (wellFormed : Context.WellFormed telescope lexical) (captured : Instantiates context telescope env)
    (ambient : context.WellFormed) (run : Evaluates env term F) :
    Denotes context (.pi .nat (.syntax .empty (.universe level))) F := by
  obtain ⟨_, _, domain, agrees, denoted⟩ :=
    family.denotesInInstantiation wellFormed captured ambient TrackedType.nat trivial .nat run
  cases (RigidType.nat.eq_of_agrees agrees)
  have before := constantMotiveTypeCode domain level
  have formed : FormsType SemanticContext.empty (.pi .nat (.universe level)) (.pi .nat (.universe level))
      (.pi .nat (.syntax .empty (.universe level))) (max 0 (level + 1)) :=
    .type (.pi (.type .nat .nat) (.type (.universe level) (.universe level))) (.pi _ .nat)
  have after := formed.denotesInInstantiation (context := context) .empty .empty (.pi _ .nat)
  have first : ReadsType (.pi .nat (.syntax (.extend .empty .nat) (.universe level)) : Value n)
      (.pi .nat (.universe level)) :=
    .pi .nat (.beta (.universe level)) (.universe level)
  have second : ReadsType (.pi .nat (.syntax .empty (.universe level)) : Value n)
      (.pi .nat (.universe level)) :=
    .pi .nat (.beta (.universe level)) (.universe level)
  exact Denotes.convert before after ⟨_, _, first, second, NormalEq.refl _⟩ denoted

end Tartlet.Proofs
