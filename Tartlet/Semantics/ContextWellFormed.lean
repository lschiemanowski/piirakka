import Tartlet.Semantics.Typing

/-!
# Well-formed contexts

`Context.WellFormed` relates an elaborated telescope to its semantic
interpretation. Each rule checks the newest declaration in the preceding
context. A stored type or body is checked by erasing its inferred levels
and requiring the typing judgment to give back the stored elaboration.

`SemanticContext.WellFormed` also supports extending a context with an
already evaluated type. `ValidType` records a formation derivation that
justifies that exact value. A dependent codomain may have been formed in a
closure's lexical context. `Instantiates` relates the saved environment to
that lexical telescope. For a parameter, `Denotes` justifies the value in
its slot at the instantiated parameter type.

Adding a binding or definition shifts the ambient indices in earlier
values while preserving the lexical slots captured by their closures.
For example, a `Pi` type formed in the empty context keeps its empty
codomain environment after weakening, while evaluating the same syntax
in the extended context would capture an extra slot. The weakening cases
carry the original formation evidence into the extended context.

Spec references use the labels in `docs/language-spec.tex`,
relative to the project root.
-/

namespace Tartlet.Semantics

/-- `Context.WellFormed context interpreted` establishes that the ordered
    declarations are well typed and have the given semantic interpretation. -/
-- ANCHOR: Context.WellFormed
inductive Context.WellFormed : {n : Nat} →
    Context n → SemanticContext n → Prop where
-- ANCHOR_END: Context.WellFormed
  /-- The empty context has no declarations to check and its interpretation
      has empty environments. See `def-context`. -/
  | empty : WellFormed .empty .empty
  /-- A local declaration `x : A` extends a well-formed context `Γ` when
      `Γ ⊢ A type_i` for some `i`. `typeForms` establishes that the stored
      term elaborates with that universe and denotes `typeValue`. The
      conclusion reflects `x` as a fresh neutral of that type. See
      `def-context` and `rule-type`. -/
  | bind
      (priorWellFormed : WellFormed prior interpreted)
      (typeForms : FormsType interpreted type.eraseLevels type typeValue level) :
      WellFormed (.bind prior type) (interpreted.bind typeValue)
  /-- A transparent declaration `x : A := t` extends a well-formed `Γ` when
      `Γ ⊢ A type_i` and `Γ ⊢ t ⇐ A`. The type and body premises recover the
      exact terms stored in the declaration. `bodyEval` evaluates the body
      in `Γ`, and the conclusion stores its value for lookups of `x`. See
      `def-context`, `rule-type`, and the definition equation in `eq-computation`. -/
  | define
      (priorWellFormed : WellFormed prior interpreted)
      (typeForms : FormsType interpreted type.eraseLevels type typeValue level)
      (bodyChecks : Checks interpreted body.eraseLevels typeValue body)
      (bodyEval : Evaluates interpreted.values body bodyValue) :
      WellFormed (.define prior type body) (interpreted.define typeValue bodyValue)

mutual
  /-- An expression both elaborates at the stated type and denotes the stated
      value. The synthesis case uses the exact type directly from lookup or
      synthesis, so a variable can supply an argument without a conversion. -/
  inductive Denotes : {n : Nat} → SemanticContext n → Value n → Value n → Prop where
    /-- If `Γ ⊢ e ⇐ A` and the elaboration evaluates to `v` in `Γ`,
        then `e` justifies `v` at `A`. See `def-context` and `rule-conv`. -/
    | checked (typing : Checks context expression type term)
        (evaluation : Evaluates context.values term value) :
        Denotes context type value
    /-- If `Γ ⊢ e ⇒ A` and the elaboration evaluates to `v`, it gives
        the same justification at the synthesized type. See `rule-var`
        and the definition rule in `programs-and-observable-results`. -/
    | synthesized (typing : Synthesizes context expression term type)
        (evaluation : Evaluates context.values term value) :
        Denotes context type value
    /-- Evaluate a checked term and its declared type in a typed instantiation
        of its lexical context. The resulting typing evidence keeps the
        precise captured values. -/
    | instantiated (wellFormed : Context.WellFormed telescope lexical)
        (instantiation : Instantiates context telescope env)
        (formation : FormsType lexical typeExpr typeTerm lexicalType level)
        (typing : Checks lexical expression lexicalType term)
        (typeEval : Evaluates env typeTerm type) (termEval : Evaluates env term value) :
        Denotes context type value
    /-- The earlier type and value shift together when a new variable is
        reflected into their ambient context. See `def-context`. -/
    | weakenBind (binder : ValidType context domain) (earlier : Denotes context type value) :
        Denotes (context.bind domain) type.weaken value.weaken
    /-- The same scope shift applies when a new slot holds a definition.
        See `def-context`. -/
    | weakenDefine (declaredType : ValidType context domain) (body : Denotes context domain definition)
        (earlier : Denotes context type value) :
        Denotes (context.define domain definition) type.weaken value.weaken

  /-- Interpret the slots of a lexical telescope in another ambient context.
      Bindings receive typed argument values. Definitions evaluate their own
      bodies in the interpretation of the preceding slots. -/
  inductive Instantiates :
      {n : Nat} → SemanticContext n → {m : Nat} → Context m → Environment n m → Prop where
    /-- An empty telescope takes an empty environment. See `def-context`. -/
    | empty : Instantiates target .empty .empty
    /-- Evaluate the declared type in the earlier slots. A value justified
        at that instantiated type fills the next slot, as in the application
        equation for a closure. See `eq-computation`. -/
    | bind (prior : Instantiates target telescope env)
        (domain : Evaluates env type typeValue)
        (argument : Denotes target typeValue value) :
        Instantiates target (.bind telescope type) (env.extend value)
    /-- The next slot of a transparent definition holds its instantiated
        body. The telescope's formation establishes its original typing.
        See `def-context` and the definition equation in `eq-computation`. -/
    | define (prior : Instantiates target telescope env)
        (definition : Evaluates env body value) :
        Instantiates target (.define telescope type body) (env.extend value)

  /-- A supplied type has a formation derivation in the current context or
      comes from the typed instantiation of a formed type in a lexical
      telescope. Both witnesses justify the exact semantic value, including
      its closure environments. -/
  -- ANCHOR: ValidType
  inductive ValidType : {n : Nat} → SemanticContext n → Value n → Prop where
  -- ANCHOR_END: ValidType
    /-- A type expression formed and evaluated in the current context
        directly justifies its value. See `rule-type`. -/
    -- ANCHOR: ValidType.formed
    | formed (formation : FormsType context expression term type level) :
        ValidType context type
    -- ANCHOR_END: ValidType.formed
    /-- A type formed in the lexical telescope can also be evaluated in a
        typed instantiation of its slots. This accommodates types returned
        by applying a codomain closure. See `rule-type` and `rule-app`. -/
    | instantiated (wellFormed : Context.WellFormed telescope lexical)
        (instantiation : Instantiates context telescope env)
        (formation : FormsType lexical expression term lexicalType level)
        (evaluation : Evaluates env term type) :
        ValidType context type
    /-- Weakening the value preserves its type formation in the extended
        context, shifting captured values and retaining closure bodies. -/
    | weakenBind (binder : ValidType context domain) (earlier : ValidType context type) :
        ValidType (context.bind domain) type.weaken
    /-- A transparent definition also extends the scope of earlier types. -/
    | weakenDefine (declaredType : ValidType context domain) (body : Denotes context domain value)
        (earlier : ValidType context type) :
        ValidType (context.define domain value) type.weaken
end

/-- A semantic context is formed by adding typed bindings and definitions in
    order. A source definition supplies its declared type through synthesis. -/
-- ANCHOR: SemanticContext.WellFormed
inductive SemanticContext.WellFormed : {n : Nat} →
    SemanticContext n → Prop where
-- ANCHOR_END: SemanticContext.WellFormed
  /-- The empty semantic context has no declaration premises. See `def-context`. -/
  -- ANCHOR: SemanticContext.WellFormed.empty
  | empty : WellFormed .empty
  -- ANCHOR_END: SemanticContext.WellFormed.empty
  /-- A local binding `x : A` extends a well-formed context when `A` is a
      valid type in that context. Formation can come directly from source,
      or from the lexical context captured by an evaluated type. The fresh
      variable is reflected at that type. See `def-context` and `rule-type`. -/
  -- ANCHOR: SemanticContext.WellFormed.bind
  | bind
      (priorWellFormed : WellFormed context)
      (typeValid : ValidType context type) :
      WellFormed (context.bind type)
  -- ANCHOR_END: SemanticContext.WellFormed.bind
  /-- In a declaration `x : A := t` with a supplied type, `Γ ⊢ A type_i`
      and `Γ ⊢ t ⇐ A` establish the type and body. The evaluated body is
      stored at that type. See `def-context` and `eq-computation`. -/
  | defineChecked
      (priorWellFormed : WellFormed context)
      (typeForms : FormsType context typeExpr typeTerm type level)
      (bodyChecks : Checks context bodyExpr type bodyTerm)
      (bodyEval : Evaluates context.values bodyTerm value) :
      WellFormed (context.define type value)
  /-- A program definition `(define x t)` uses `Γ ⊢ t ⇒ A` to obtain its
      declared type. If the elaborated body evaluates to `v` in `Γ`, the
      extended context stores `x : A := v`. See `def-context` and
      `programs-and-observable-results`. Validity of the synthesized type
      is a metatheoretic obligation. -/
  -- ANCHOR: SemanticContext.WellFormed.define
  | define
      (priorWellFormed : WellFormed context)
      (synthesis : Synthesizes context bodyExpr bodyTerm type)
      (bodyEval : Evaluates context.values bodyTerm value) :
      WellFormed (context.define type value)
  -- ANCHOR_END: SemanticContext.WellFormed.define

end Tartlet.Semantics
