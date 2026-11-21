import Tartlet.Proofs.BindingComparison

/-!
# Comparing type read-backs

Dependent type comparison follows the read-back derivation. The
comparison passes through the binder using its fresh opening, or through
the carrier and endpoints of an equality. Blocked codes and comparisons
of inhabitants are supplied separately.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

inductive QuoteDerivation where
  | type (context : SemanticContext n) (read : ReadsType (n := n) value term)
  | term (context : SemanticContext n) (read : ReadsTerm (n := n) type value term)
  | neutral (context : SemanticContext n) (read : ReadsNeutral (n := n) value term)

inductive QuoteDerivation.Child : QuoteDerivation → QuoteDerivation → Prop where
  | piDomain : Child (.type context A) (.type context (.pi A applied B))
  | piBody {A : ReadsType domain domainTerm} :
      Child (.type (context.bind domain) B) (.type context (.pi A applied B))
  | sigmaDomain : Child (.type context A) (.type context (.sigma A applied B))
  | sigmaBody {A : ReadsType domain domainTerm} :
      Child (.type (context.bind domain) B) (.type context (.sigma A applied B))
  | equalityCarrier : Child (.type context A) (.type context (.eq A a b))
  | equalityLeft : Child (.term context a) (.type context (.eq A a b))
  | equalityRight : Child (.term context b) (.type context (.eq A a b))
  | successor : Child (.term context p) (.term context (.add1 p))
  | universeCode : Child (.type context A) (.term context (.universe i A))
  | functionBody {codomain : Closure n} {domain function : Value n}
      {opened : AppliesClosure codomain.weaken domain.freshNeutral bodyType}
      {applied : Applies function.weaken domain.freshNeutral bodyValue} :
      Child (.term (context.bind domain) body) (.term context (.lam opened applied body))
  | pairHead : Child (.term context head) (.term context (.pair first applied second head tail))
  | pairTail : Child (.term context tail) (.term context (.pair first applied second head tail))
  | typeNeutral {read : ReadsNeutral head quotedTerm} : Child (.neutral context read) (.type context (.neutral (level := level) read))
  | termNeutral {read : ReadsNeutral head quotedTerm} : Child (.neutral context read) (.term context (.neutral (stored := stored) plain read))
  | termAbsurd {read : ReadsNeutral head quotedTerm} : Child (.neutral context read) (.term context (.absurd read))
  | appHead : Child (.neutral context head) (.neutral context (.app head arg))
  | appOperand : Child (.term context arg) (.neutral context (.app head arg))
  | carHead : Child (.neutral context head) (.neutral context (.car head))
  | cdrHead : Child (.neutral context head) (.neutral context (.cdr head))
  | absurdHead : Child (.neutral context head) (.neutral context (.indAbsurd level head code))
  | absurdOperand : Child (.term context code) (.neutral context (.indAbsurd level head code))
  | inductionHead : Child (.neutral context head) (.neutral context (.indNat level head motive base step))
  | inductionMotive : Child (.term context motive) (.neutral context (.indNat level head motive base step))
  | inductionBase : Child (.term context base) (.neutral context (.indNat level head motive base step))
  | inductionStep : Child (.term context step) (.neutral context (.indNat level head motive base step))
  | transportHead : Child (.neutral context head) (.neutral context (.replace level head motive base))
  | transportMotive : Child (.term context motive) (.neutral context (.replace level head motive base))
  | transportBase : Child (.term context base) (.neutral context (.replace level head motive base))

inductive QuoteDerivation.Descendant : QuoteDerivation → QuoteDerivation → Prop where
  | root : Descendant node node
  | within : Child node root → Descendant leaf node → Descendant leaf root

inductive ReadsBlocked : {n : Nat} → {type value : Value n} → {term : Term n} →
    ReadsTerm type value term → Prop where
  | neutral (plain : PlainNeutralType A) (read : ReadsNeutral head term) :
      ReadsBlocked (.neutral (stored := stored) plain read)

/-- The blocked portions of two read-backs need comparison at their
    own typed origins. The evidence is indexed by the original reads
    so there is no comparison claim about arbitrary raw neutral values. -/
structure QuotedComparisons (leftRoot rightRoot : QuoteDerivation) : Prop where
  blockedType : ∀ {n} {source target : SemanticContext n} {left right : Neutral n} {i j}
    {lhs rhs : Term n} {readLeft : ReadsNeutral left lhs} {readRight : ReadsNeutral right rhs},
    QuoteDerivation.Descendant (.type source (.neutral (level := i) readLeft)) leftRoot →
    QuoteDerivation.Descendant (.type target (.neutral (level := j) readRight)) rightRoot →
    BindingComparison source target →
    StableType source (.neutral (.universe i) left) →
    StableType target (.neutral (.universe j) right) →
    NormalEq lhs rhs →
    DiagonalTypeComparison source target (.neutral (.universe i) left) (.neutral (.universe j) right)
  blockedTerm : ∀ {n} {source target : SemanticContext n} {A B a b : Value n} {lhs rhs : Term n}
    {readLeft : ReadsTerm A a lhs} {readRight : ReadsTerm B b rhs},
    QuoteDerivation.Descendant (.term source readLeft) leftRoot →
    QuoteDerivation.Descendant (.term target readRight) rightRoot →
    (ReadsBlocked readLeft ∨ ReadsBlocked readRight) →
    BindingComparison source target →
    StableOperand source A a → StableOperand target B b →
    DiagonalTypeComparison source target A B →
    NormalEq lhs rhs →
    DiagonalValueComparison source target A B a b

theorem QuotedComparisons.forChildren {left right newLeft newRight : QuoteDerivation}
    (comparisons : QuotedComparisons left right)
    (leftEdge : QuoteDerivation.Child newLeft left) (rightEdge : QuoteDerivation.Child newRight right) :
    QuotedComparisons newLeft newRight where
  blockedType := by
    intro _ _ _ _ _ _ _ _ _ readLeft readRight lhs rhs
    exact comparisons.blockedType (readLeft := readLeft) (readRight := readRight)
      (.within leftEdge lhs) (.within rightEdge rhs)
  blockedTerm := by
    intro _ _ _ _ _ _ _ _ _ readLeft readRight lhs rhs
    exact comparisons.blockedTerm (readLeft := readLeft) (readRight := readRight)
      (.within leftEdge lhs) (.within rightEdge rhs)

theorem DiagonalTypeComparison.of_projection {source target : SemanticContext n} {left right : Neutral n}
    (stable : StableType source (.neutral (.universe i) left))
    (projection : NeutralProjection left) (agreement : NeutralsAgree left right) :
    DiagonalTypeComparison source target (.neutral (.universe i) left) (.neutral (.universe j) right) := by
  intro _ _ _ _ _ _ sub _ lhs rhs
  have model : RelatedTypeAt .standard _ _ (.neutral (.universe i) left) := stable sub
  obtain ⟨_, _, candidate, level, atLeft, atRight, interpreted⟩ :=
    RelatedTypeComparison.of_neutral_projection (j := j) projection agreement model
  cases lhs.deterministic atLeft
  cases rhs.deterministic atRight
  exact ⟨candidate, level, interpreted⟩

private theorem RigidType.compare_read {source target : SemanticContext n} {A B : Value n}
    (rigid : RigidType A) (stable : StableType source A)
    (left : ReadsType A lhs) (right : ReadsType B rhs) (equal : NormalEq lhs rhs) :
    DiagonalTypeComparison source target A B :=
  fun sub revised lhs rhs =>
    DiagonalTypeComparison.of_rigid stable ⟨_, _, left, right, equal⟩ (.inl rigid) sub revised lhs rhs

mutual
  theorem _root_.Tartlet.Semantics.ReadsType.compares {source target : SemanticContext n}
      {leftType rightType : Value n}
      (left : ReadsType leftType lhs) (right : ReadsType rightType rhs) (equal : NormalEq lhs rhs)
      (leftStable : StableType source leftType) (rightStable : StableType target rightType)
      (bindings : BindingComparison source target)
      (comparisons : QuotedComparisons (.type source left) (.type target right)) :
      DiagonalTypeComparison source target leftType rightType :=
    match left with
    | .nat => RigidType.compare_read .nat leftStable .nat right equal
    | .atom => RigidType.compare_read .atom leftStable .atom right equal
    | .trivial => RigidType.compare_read .trivial leftStable .trivial right equal
    | .absurd => RigidType.compare_read .absurd leftStable .absurd right equal
    | .universe level => RigidType.compare_read (.universe level) leftStable (.universe level) right equal
    | .pi domain opened body => by
      cases right with
      | pi domain' opened' body' =>
        have parts : NormalEq _ _ ∧ NormalEq _ _ := equal
        have domains : DiagonalTypeComparison source target _ _ :=
          domain.compares domain' parts.1 leftStable.piDomain rightStable.piDomain bindings
          (comparisons.forChildren (.piDomain (A := domain) (applied := opened) (B := body))
            (.piDomain (A := domain') (applied := opened') (B := body')))
        exact DiagonalTypeComparison.pi leftStable rightStable domains opened opened'
          (body.compares body' parts.2 (leftStable.openPi opened) (rightStable.openPi opened') (bindings.bind domains)
            (comparisons.forChildren (.piBody (A := domain) (applied := opened) (B := body))
              (.piBody (A := domain') (applied := opened') (B := body'))))
      | neutral head => cases head <;> exact False.elim equal
      | _ => exact False.elim equal
    | .sigma domain opened body => by
      cases right with
      | sigma domain' opened' body' =>
        have parts : NormalEq _ _ ∧ NormalEq _ _ := equal
        have domains : DiagonalTypeComparison source target _ _ :=
          domain.compares domain' parts.1 leftStable.sigmaDomain rightStable.sigmaDomain bindings
          (comparisons.forChildren (.sigmaDomain (A := domain) (applied := opened) (B := body))
            (.sigmaDomain (A := domain') (applied := opened') (B := body')))
        exact DiagonalTypeComparison.sigma leftStable rightStable domains opened opened'
          (body.compares body' parts.2 (leftStable.openSigma opened) (rightStable.openSigma opened') (bindings.bind domains)
            (comparisons.forChildren (.sigmaBody (A := domain) (applied := opened) (B := body))
              (.sigmaBody (A := domain') (applied := opened') (B := body'))))
      | neutral head => cases head <;> exact False.elim equal
      | _ => exact False.elim equal
    | .eq carrier initial final => by
      cases right with
      | eq carrier' initial' final' =>
        have parts : NormalEq _ _ ∧ NormalEq _ _ ∧ NormalEq _ _ := equal
        have types : DiagonalTypeComparison source target _ _ :=
          carrier.compares carrier' parts.1 leftStable.equalityCarrier rightStable.equalityCarrier bindings
          (comparisons.forChildren (.equalityCarrier (A := carrier) (a := initial) (b := final))
            (.equalityCarrier (A := carrier') (a := initial') (b := final')))
        exact DiagonalTypeComparison.equality
          (initial.compares initial' parts.2.1 leftStable.equalityLeft rightStable.equalityLeft types bindings
            (comparisons.forChildren (.equalityLeft (A := carrier) (a := initial) (b := final))
              (.equalityLeft (A := carrier') (a := initial') (b := final'))))
          (final.compares final' parts.2.2 leftStable.equalityRight rightStable.equalityRight types bindings
            (comparisons.forChildren (.equalityRight (A := carrier) (a := initial) (b := final))
              (.equalityRight (A := carrier') (a := initial') (b := final'))))
      | neutral head => cases head <;> exact False.elim equal
      | _ => exact False.elim equal
    | .neutral head => by
      cases right with
      | neutral head' =>
        exact comparisons.blockedType (readLeft := head) (readRight := head') .root .root bindings leftStable rightStable equal
      | _ => cases head <;> exact False.elim equal
  termination_by structural left


  theorem _root_.Tartlet.Semantics.ReadsTerm.compares {source target : SemanticContext n}
      {A B a b : Value n}
      (left : ReadsTerm A a lhs) (right : ReadsTerm B b rhs) (equal : NormalEq lhs rhs)
      (leftStable : StableOperand source A a) (rightStable : StableOperand target B b)
      (types : DiagonalTypeComparison source target A B)
      (bindings : BindingComparison source target)
      (comparisons : QuotedComparisons (.term source left) (.term target right)) :
      DiagonalValueComparison source target A B a b :=
    match left with
    | .zero => by
      cases right with
      | zero =>
        exact DiagonalValueComparison.same_replay leftStable types (fun lhs rhs => lhs.deterministic rhs)
      | neutral _ head => cases head <;> exact False.elim equal
      | «universe» _ read =>
        cases read with
        | neutral head => cases head <;> exact False.elim equal
        | _ => exact False.elim equal
      | _ => exact False.elim equal
    | .add1 predecessor => by
      cases right with
      | add1 other =>
        exact DiagonalValueComparison.add1
          (predecessor.compares other equal leftStable.natPred rightStable.natPred types bindings
            (comparisons.forChildren (.successor (p := predecessor)) (.successor (p := other))))
      | neutral _ head => cases head <;> exact False.elim equal
      | «universe» _ read =>
        cases read with
        | neutral head => cases head <;> exact False.elim equal
        | _ => exact False.elim equal
      | _ => exact False.elim equal
    | .quote _ => by
      cases right with
      | quote =>
        have same : Value.quote _ = Value.quote _ := congrArg (Value.quote (n := n)) equal
        cases same
        exact DiagonalValueComparison.same_replay leftStable types (fun lhs rhs => lhs.deterministic rhs)
      | neutral _ head => cases head <;> exact False.elim equal
      | «universe» _ read =>
        cases read with
        | neutral head => cases head <;> exact False.elim equal
        | _ => exact False.elim equal
      | _ => exact False.elim equal
    | .sole _ => by
      cases right with
      | sole => exact DiagonalValueComparison.trivial leftStable rightStable
      | neutral _ head => cases head <;> exact False.elim equal
      | «universe» _ read =>
        cases read with
        | neutral head => cases head <;> exact False.elim equal
        | _ => exact False.elim equal
      | _ => exact False.elim equal
    | .same => by
      cases right with
      | same =>
        exact DiagonalValueComparison.same_replay leftStable types (fun lhs rhs => lhs.deterministic rhs)
      | neutral _ head => cases head <;> exact False.elim equal
      | «universe» _ read =>
        cases read with
        | neutral head => cases head <;> exact False.elim equal
        | _ => exact False.elim equal
      | _ => exact False.elim equal
    | .absurd _ => by
      cases right with
      | absurd => exact DiagonalValueComparison.absurd leftStable rightStable
      | neutral _ head => cases head <;> exact False.elim equal
      | «universe» _ read =>
        cases read with
        | neutral head => cases head <;> exact False.elim equal
        | _ => exact False.elim equal
      | _ => exact False.elim equal
    | .universe i code => by
      cases right with
      | «universe» j other =>
        exact DiagonalValueComparison.universes leftStable types
          (code.compares other equal leftStable.code rightStable.code bindings
            (comparisons.forChildren (.universeCode (i := i) (A := code))
              (.universeCode (i := j) (A := other))))
      | neutral plain head =>
        exact comparisons.blockedTerm (readLeft := .universe i code) (readRight := .neutral plain head)
          .root .root (.inr (.neutral plain head)) bindings leftStable rightStable types equal
      | _ =>
        cases code <;> try exact False.elim equal
        all_goals cases ‹ReadsNeutral _ _› <;> exact False.elim equal
    | .lam opened applied body => by
      cases right with
      | lam opened' applied' body' =>
        have bodyTypes : DiagonalTypeComparison _ _ _ _ :=
          DiagonalTypeComparison.openPi leftStable.type rightStable.type types opened opened'
        have domainTypes : DiagonalTypeComparison _ _ _ _ :=
          DiagonalTypeComparison.piDomain leftStable.type rightStable.type types
        exact DiagonalValueComparison.pi leftStable rightStable types opened opened' applied applied'
          (body.compares body' equal (leftStable.openPi opened applied) (rightStable.openPi opened' applied')
            bodyTypes (bindings.bind domainTypes)
            (comparisons.forChildren (.functionBody (opened := opened) (applied := applied) (body := body))
              (.functionBody (opened := opened') (applied := applied') (body := body'))))
      | neutral _ head => cases head <;> exact False.elim equal
      | «universe» _ read =>
        cases read with
        | neutral head => cases head <;> exact False.elim equal
        | _ => exact False.elim equal
      | _ => exact False.elim equal
    | .pair first fiber last head tail => by
      cases right with
      | pair first' fiber' last' head' tail' =>
        have parts : NormalEq _ _ ∧ NormalEq _ _ := equal
        obtain ⟨leftHead, leftTail⟩ := leftStable.sigmaFields first fiber last
        obtain ⟨rightHead, rightTail⟩ := rightStable.sigmaFields first' fiber' last'
        have headTypes : DiagonalTypeComparison _ _ _ _ :=
          DiagonalTypeComparison.sigmaDomain leftStable.type rightStable.type types
        have heads : DiagonalValueComparison _ _ _ _ _ _ :=
          head.compares head' parts.1 leftHead rightHead headTypes bindings
            (comparisons.forChildren
              (.pairHead (first := first) (applied := fiber) (second := last) (head := head) (tail := tail))
              (.pairHead (first := first') (applied := fiber') (second := last') (head := head') (tail := tail')))
        have tailTypes : DiagonalTypeComparison _ _ _ _ :=
          DiagonalTypeComparison.sigmaFiber leftStable.type rightStable.type types leftHead rightHead heads fiber fiber'
        exact DiagonalValueComparison.sigma leftStable rightStable types first first' last last' fiber fiber' heads
          (tail.compares tail' parts.2 leftTail rightTail tailTypes bindings
            (comparisons.forChildren
              (.pairTail (first := first) (applied := fiber) (second := last) (head := head) (tail := tail))
              (.pairTail (first := first') (applied := fiber') (second := last') (head := head') (tail := tail'))))
      | neutral _ head => cases head <;> exact False.elim equal
      | «universe» _ read =>
        cases read with
        | neutral head => cases head <;> exact False.elim equal
        | _ => exact False.elim equal
      | _ => exact False.elim equal
    | .neutral plain head =>
      comparisons.blockedTerm (readLeft := .neutral plain head) (readRight := right)
        .root .root (.inl (.neutral plain head)) bindings leftStable rightStable types equal
  termination_by structural left
end

private theorem neutral_projection_replays {s : Environment m n} {stored stored' : Value n}
    {head head' : Neutral n} (projection : NeutralProjection head)
    (left : ReadsNeutral head lhs) (right : ReadsNeutral head' rhs) (same : NormalEq lhs rhs)
    (lhs : Value.Reevaluates s (.neutral stored head) x)
    (rhs : Value.Reevaluates s (.neutral stored' head') y) : x = y := by
  cases projection.eq_of_reads left right same
  cases lhs with
  | neutral first =>
    cases rhs with
    | neutral second => exact first.deterministic second

/-- A variable or projection chain has no saved arguments to justify.
    Comparison of its quotes gives equality of the replays directly. -/
theorem DiagonalValueComparison.of_projection {source target : SemanticContext n} {A B stored b : Value n}
    {head : Neutral n} {lhs rhs : Term n}
    (stable : StableOperand source A (.neutral stored head)) (types : DiagonalTypeComparison source target A B)
    (projection : NeutralProjection head) (left : ReadsNeutral head lhs) (right : ReadsTerm B b rhs)
    (same : NormalEq lhs rhs) : DiagonalValueComparison source target A B (.neutral stored head) b := by
  cases right with
  | neutral _ right =>
    exact DiagonalValueComparison.same_replay stable types
      (fun atLeft atRight => neutral_projection_replays projection left right same atLeft atRight)
  | «universe» _ read =>
    cases read with
    | neutral right =>
      exact DiagonalValueComparison.same_replay stable types
        (fun atLeft atRight => neutral_projection_replays projection left right same atLeft atRight)
    | _ => cases left <;> exact False.elim same
  | _ => cases left <;> exact False.elim same

theorem RelatedSubstitution.left_diagonal {context : SemanticContext n} {s t env env' : Environment m n}
    (substitution : RelatedSubstitution .standard context s t env env') :
    RelatedSubstitution .standard context s s env env := by
  refine ⟨substitution.leftReevaluation, substitution.leftReevaluation, ?_⟩
  intro slot
  obtain ⟨_, _, relation, _, left, _, model, member⟩ := substitution.lookup slot
  obtain ⟨diagonal, atDiagonal⟩ := InterpretedAt.compose model (InterpretedAt.flip model)
  have held := InterpretedAt.transitive model member (InterpretedAt.symmetric model member)
  exact ⟨_, _, diagonal, _, left, left, atDiagonal,
    (InterpretedAt.holds_iff_shared model atDiagonal (.inl rfl) id).mp held⟩

/-- A source type comparison gives the joint interpretation needed in an
    application of the conversion rule. -/
theorem DiagonalTypeComparison.localComparison {context : SemanticContext n} {A B : Value n}
    {s t env env' : Environment m n}
    (types : DiagonalTypeComparison context context A B)
    (substitution : RelatedSubstitution .standard context s t env env')
    (left : RelatedTypeAt .standard s s A) (right : RelatedTypeAt .standard s s B) :
    RelatedTypeComparison s A B := by
  obtain ⟨_, _, _, _, atLeft, _, _⟩ := left
  obtain ⟨_, _, _, _, atRight, _, _⟩ := right
  have sub := substitution.left_diagonal
  obtain ⟨joint, level, interpreted⟩ := types sub sub atLeft atRight
  exact ⟨_, _, joint, level, atLeft, atRight, interpreted⟩

/-- A diagonal comparison at one carrier can be used at the paired
    carrier of the equality currently being checked. -/
theorem DiagonalValueComparison.localEndpoints {context : SemanticContext n} {A a b : Value n}
    {s t env env' : Environment m n} {L R : Value m}
    {carrier : RelatedCandidate L R}
    (values : DiagonalValueComparison context context A A a b)
    (substitution : RelatedSubstitution .standard context s t env env')
    (atType : Value.Reevaluates s A L)
    (left : Value.Reevaluates s a x) (right : Value.Reevaluates s b y)
    (model : InterpretedAt .standard level carrier) :
    carrier.holds id x y := by
  have sub := substitution.left_diagonal
  obtain ⟨_, _, interpreted, member⟩ := values sub sub atType atType left right
  exact (InterpretedAt.holds_iff_shared interpreted model (.inl rfl) id).mp member

theorem TypeOrigin.compare {context : SemanticContext n} {A B : Value n}
    (left : TypeOrigin available context A) (right : TypeOrigin available context B)
    (comparisons : ∀ {node}, available node → LocalComparisons node)
    (lhs : ReadsType A leftTerm) (rhs : ReadsType B rightTerm) (equal : NormalEq leftTerm rightTerm)
    (quoted : QuotedComparisons (.type context lhs) (.type context rhs)) :
    DiagonalTypeComparison context context A B :=
  lhs.compares rhs equal (left.stable comparisons) (right.stable comparisons) BindingComparison.refl quoted

theorem OperandOrigin.compareEndpoints {context : SemanticContext n} {A a b : Value n}
    (carrier : TypeOrigin available context A)
    (left : OperandOrigin available context A a) (right : OperandOrigin available context A b)
    (comparisons : ∀ {node}, available node → LocalComparisons node)
    (lhs : ReadsTerm A a leftTerm) (rhs : ReadsTerm A b rightTerm) (equal : NormalEq leftTerm rightTerm)
    (quoted : QuotedComparisons (.term context lhs) (.term context rhs)) :
    DiagonalValueComparison context context A A a b :=
  lhs.compares rhs equal (left.stable comparisons) (right.stable comparisons)
    (DiagonalTypeComparison.identical (carrier.stable comparisons)) BindingComparison.refl quoted

/-- A read-back may contain variable and projection spines without
    storing any eliminator operands at those spines. -/
structure ProjectionQuotes (root : QuoteDerivation) : Prop where
  type : ∀ {n} {context : SemanticContext n} {p : Neutral n} {term : Term n} {level}
    {read : ReadsNeutral p term},
    QuoteDerivation.Descendant (.type context (.neutral (level := level) read)) root → NeutralProjection p
  term : ∀ {n} {context : SemanticContext n} {p : Neutral n} {type stored : Value n} {term : Term n}
    {plain : PlainNeutralType type} {read : ReadsNeutral p term},
    QuoteDerivation.Descendant (.term context (.neutral (stored := stored) plain read)) root → NeutralProjection p

theorem QuotedComparisons.of_projections {left right : QuoteDerivation}
    (source : ProjectionQuotes left) (target : ProjectionQuotes right) : QuotedComparisons left right where
  blockedType := by
    intro _ _ _ _ _ _ _ _ _ lhs rhs leftPath _ _ stable _ same
    exact DiagonalTypeComparison.of_projection stable (source.type (read := lhs) leftPath) ⟨_, _, lhs, rhs, same⟩
  blockedTerm := by
    intro _ _ _ _ _ _ _ _ _ lhs rhs leftPath rightPath blocked _ stable stable' types same
    rcases blocked with h | h
    · cases h with
      | neutral plain head =>
        exact DiagonalValueComparison.of_projection stable types
          (source.term (plain := plain) (read := head) leftPath) head rhs same
    · cases h with
      | neutral plain head =>
        exact DiagonalValueComparison.symm (DiagonalValueComparison.of_projection stable'
          (DiagonalTypeComparison.symm types) (target.term (plain := plain) (read := head) rightPath) head lhs same.symm)

/-- The exact pair of reads that supplies the agreement at a typing site. -/
inductive TypingDerivation.Quotes : TypingDerivation → QuoteDerivation → QuoteDerivation → Prop where
  | check (typed : Synthesizes context expression term A)
      (left : ReadsType A lhs) (right : ReadsType B rhs) (equal : NormalEq lhs rhs) :
      Quotes (.check (.conv typed ⟨_, _, left, right, equal⟩)) (.type context left) (.type context right)
  | motive (typed : Synthesizes context expression term (.pi A codomain))
      (opened : AppliesClosure codomain.weaken B.freshNeutral (.universe level))
      (evaluated : Evaluates context.values term value)
      (left : ReadsType A lhs) (right : ReadsType B rhs) (equal : NormalEq lhs rhs) :
      Quotes (.motive (.synth typed ⟨_, _, left, right, equal⟩ opened evaluated)) (.type context left) (.type context right)
  | endpoints {context : SemanticContext n} (left : ReadsTerm A a lhs) (right : ReadsTerm A b rhs)
      (equal : NormalEq lhs rhs) :
      Quotes (.check (.same (context := context) ⟨_, _, left, right, equal⟩)) (.term context left) (.term context right)

/-- Reduce local conversion to the read-back comparisons at its exact
    typing origins. Availability names previously established comparisons
    required to interpret the origins. -/
theorem LocalComparisons.ofQuotedOrigins {root : TypingDerivation} {available : TypingDerivation → Prop}
    (input : InputOrigin available root)
    (earlier : ∀ {node}, TypingDerivation.Earlier node root → available node)
    (prior : ∀ {node}, available node → LocalComparisons node)
    (quoted : ∀ {node left right}, TypingDerivation.Descendant node root → TypingDerivation.Quotes node left right →
      QuotedComparisons left right) :
    LocalComparisons root where
  check := by
    intro _ _ _ _ _ _ _ _ _ _ _ typed agrees path sub leftModel rightModel
    have ⟨inputAtSite, earlierAtSite⟩ := input.forDescendant earlier path
    obtain ⟨initial, final⟩ := inputAtSite.checkComparison (typed := typed) (agrees := agrees) earlierAtSite
    obtain ⟨_, _, lhs, rhs, equal⟩ := agrees
    exact DiagonalTypeComparison.localComparison
      (initial.compare final prior lhs rhs equal (quoted path (.check typed lhs rhs equal))) sub leftModel rightModel
  motive := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ typed agrees opened evaluated path sub leftModel rightModel
    have ⟨inputAtSite, earlierAtSite⟩ := input.forDescendant earlier path
    obtain ⟨initial, final⟩ :=
      inputAtSite.motiveComparison (typed := typed) (agrees := agrees) (opened := opened) (evaluated := evaluated)
        earlierAtSite
    obtain ⟨_, _, lhs, rhs, equal⟩ := agrees
    exact DiagonalTypeComparison.localComparison
      (initial.compare final prior lhs rhs equal (quoted path (.motive typed opened evaluated lhs rhs equal)))
      sub leftModel rightModel
  endpoints := by
    intro _ _ context _ _ _ _ _ _ _ agrees path sub _ _ _ _ _ _ _ _ atType _ left right model _ _
    have ⟨inputAtSite, _⟩ := input.forDescendant earlier path
    obtain ⟨carrier, initial, final⟩ := inputAtSite.endpointComparison (agrees := agrees)
    obtain ⟨_, _, lhs, rhs, equal⟩ := agrees
    exact DiagonalValueComparison.localEndpoints
      (OperandOrigin.compareEndpoints carrier initial final prior lhs rhs equal
        (quoted path (.endpoints (context := context) lhs rhs equal))) sub atType left right model

end Tartlet.Proofs
