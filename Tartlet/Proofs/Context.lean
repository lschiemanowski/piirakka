import Tartlet.Semantics.ContextWellFormed

namespace Tartlet.Semantics

/-- A well-formed telescope has the interpretation recorded by its
    formation derivation. The type-formation premises supply evaluation
    of the declared types. -/
theorem Context.WellFormed.interprets {context : Context n} {interpreted : SemanticContext n}
    (wellFormed : context.WellFormed interpreted) : context.Interprets interpreted := by
  induction wellFormed with
  | empty => exact .empty
  | bind _ typeForms priorInterprets =>
    cases typeForms with
    | type _ typeEval => exact .bind priorInterprets typeEval
  | define _ typeForms _ bodyEval priorInterprets =>
    cases typeForms with
    | type _ typeEval => exact .define priorInterprets typeEval bodyEval

/-- Checking the telescope establishes well-formedness of its interpretation. -/
theorem Context.WellFormed.semantic {context : Context n} {interpreted : SemanticContext n}
    (wellFormed : context.WellFormed interpreted) : interpreted.WellFormed := by
  induction wellFormed with
  | empty => exact .empty
  | bind _ typeForms priorWellFormed => exact .bind priorWellFormed (.formed typeForms)
  | define _ typeForms bodyChecks bodyEval priorWellFormed =>
    exact .defineChecked priorWellFormed typeForms bodyChecks bodyEval

end Tartlet.Semantics
