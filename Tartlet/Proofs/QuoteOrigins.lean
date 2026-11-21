import Tartlet.Proofs.SpineOrigins

/-!
# Comparing quotations with saved origins

The stored type of a neutral may differ from the type at which it is
read back. The origin records the comparison that justifies that change
of type. The comparison proof recurses on the quoted syntax and follows
its recorded source scopes when it reaches a neutral.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

theorem DiagonalValueComparison.atExpected {source target : SemanticContext n}
    {A B X Y a b : Value n}
    (storedL : StableType source X) (storedR : StableType target Y)
    (cast : DiagonalTypeComparison source source X A)
    (types : DiagonalTypeComparison source target A B)
    (values : DiagonalValueComparison source target X Y a b) :
    DiagonalValueComparison source target A B a b := by
  intro _ _ _ _ _ _ _ _ sub revised left right atA atB
  obtain ⟨_, _, _, _, typeL, _, _⟩ := storedL sub
  obtain ⟨_, _, _, _, typeR, _, _⟩ := storedR revised
  obtain ⟨_, _, storedModel, member⟩ := values sub revised typeL typeR atA atB
  obtain ⟨_, _, castModel⟩ := cast sub sub typeL left
  obtain ⟨joint, level, model⟩ := types sub revised left right
  have casted := (InterpretedAt.holds_iff_shared storedModel castModel (.inl rfl) id).mp member
  exact ⟨joint, level, model, (InterpretedAt.holds_iff_composable castModel model id).mp casted⟩

structure QuotedSpine (context : SemanticContext n) (expected stored : Value n) (head : Neutral n) : Prop where
  spine : SpineOrigin context stored head
  storedType : StableType context stored
  conversion : DiagonalTypeComparison context context stored expected

structure QuotedSpineOrigins (root : QuoteDerivation) : Prop where
  code : ∀ {n} {context : SemanticContext n} {head : Neutral n} {term : Term n} {level}
    {read : ReadsNeutral head term},
    QuoteDerivation.Descendant (.type context (.neutral (level := level) read)) root →
    SpineOrigin context (.universe level) head
  term : ∀ {n} {context : SemanticContext n} {A stored : Value n} {head : Neutral n} {term : Term n}
    {read : ReadsTerm A (.neutral stored head) term} {spine : ReadsNeutral head term},
    QuoteDerivation.Descendant (.term context read) root →
    QuoteDerivation.Descendant (.neutral context spine) (.term context read) →
    QuotedSpine context A stored head

theorem QuoteDerivation.Descendant.trans (first : QuoteDerivation.Descendant low middle)
    (last : QuoteDerivation.Descendant middle high) : QuoteDerivation.Descendant low high := by
  induction last with
  | root => exact first
  | within edge _ ih => exact .within edge (ih first)

theorem QuotedSpineOrigins.forDescendant (origins : QuotedSpineOrigins root)
    (path : QuoteDerivation.Descendant node root) : QuotedSpineOrigins node where
  code := by
    intro _ _ _ _ _ read within
    exact origins.code (read := read) (within.trans path)
  term := by
    intro _ _ _ _ _ _ read spine within part
    exact origins.term (read := read) (spine := spine) (within.trans path) part

noncomputable def QuoteDerivation.complexity : QuoteDerivation → Nat
  | @QuoteDerivation.neutral _ _ quoted _ _ => 3 * sizeOf quoted
  | @QuoteDerivation.type _ _ quoted _ _ => 3 * sizeOf quoted + 1
  | @QuoteDerivation.term _ _ _ quoted _ _ => 3 * sizeOf quoted + 2

theorem QuoteDerivation.Child.complexity_lt (edge : QuoteDerivation.Child node root) :
    node.complexity < root.complexity := by
  cases edge <;> simp [QuoteDerivation.complexity] <;> omega

theorem QuoteDerivation.Descendant.complexity_le {node root : QuoteDerivation} (path : QuoteDerivation.Descendant node root) :
    node.complexity ≤ root.complexity := by
  induction path with
  | root => exact Nat.le_refl _
  | within edge _ ih => exact Nat.le_trans ih (Nat.le_of_lt edge.complexity_lt)

private theorem ReadsNeutral.matchedTerm {n : Nat} {head : Neutral n} {A value : Value n}
    {lhs rhs : Term n}
    (left : ReadsNeutral head lhs) (right : ReadsTerm A value rhs) (same : NormalEq lhs rhs)
    (context : SemanticContext n) :
    ∃ (stored : Value n) (target : Neutral n) (read : ReadsNeutral target rhs),
      value = .neutral stored target ∧
      QuoteDerivation.Descendant (.neutral context read) (.term context right) := by
  cases right with
  | neutral plain read =>
    exact ⟨_, _, read, rfl, .within (.termNeutral (plain := plain) (read := read)) .root⟩
  | «universe» level code =>
    cases code with
    | neutral read =>
      exact ⟨_, _, read, rfl, .within (.universeCode (i := level) (A := .neutral read))
        (.within (.typeNeutral (read := read)) .root)⟩
    | _ => cases left <;> exact False.elim same
  | _ => cases left <;> exact False.elim same

private def SpineQuoteComparison (source target : QuoteDerivation) : Prop :=
  QuotedSpineOrigins source → QuotedSpineOrigins target → QuotedComparisons source target

/-- Typed origins for the blocked parts suffice to compare the complete
    quotations. The recursive calls for each blocked part use the smaller
    neutral read-back, including when the quoted term itself is unchanged. -/
theorem QuotedComparisons.of_spineOrigins {left right : QuoteDerivation}
    (source : QuotedSpineOrigins left) (target : QuotedSpineOrigins right) :
    QuotedComparisons left right := by
  have prove (size : Nat) : ∀ left right : QuoteDerivation, left.complexity = size →
      SpineQuoteComparison left right := by
    induction size using Nat.strongRecOn with
    | ind size earlier =>
      intro lhs rhs measureL sourceOrigins targetOrigins
      refine ⟨?_, ?_⟩
      · intro _ source target _ _ i j _ _ first second firstPath secondPath bindings _ _ same
        let atLeft := QuoteDerivation.Child.typeNeutral (context := source) (level := i) (read := first)
        let atRight := QuoteDerivation.Child.typeNeutral (context := target) (level := j) (read := second)
        have below := Nat.lt_of_lt_of_le atLeft.complexity_lt firstPath.complexity_le
        rw [measureL] at below
        have leftPath := (QuoteDerivation.Descendant.within atLeft .root).trans firstPath
        have rightPath := (QuoteDerivation.Descendant.within atRight .root).trans secondPath
        have compared := earlier _ below _ _ rfl
          (sourceOrigins.forDescendant leftPath) (targetOrigins.forDescendant rightPath)
        intro _ _ _ _ _ _ sub revised replayL replayR
        exact DiagonalValueComparison.codes (first.comparesWithOrigins second
          (sourceOrigins.code (read := first) firstPath) (targetOrigins.code (read := second) secondPath)
          bindings same compared) sub revised replayL replayR
      · intro _ source target A B a b _ _ first second firstPath secondPath blocked bindings _ _ types same
        rcases blocked with blocked | blocked
        · cases blocked with
          | @neutral _ _ stored plain head =>
            obtain ⟨_, _, other, rfl, underRight⟩ := ReadsNeutral.matchedTerm head second same target
            let atLeft := QuoteDerivation.Child.termNeutral (context := source) (stored := stored) (plain := plain) (read := head)
            let underLeft := QuoteDerivation.Descendant.within atLeft .root
            have leftOrigin := sourceOrigins.term (read := .neutral (stored := stored) plain head) (spine := head) firstPath underLeft
            have rightOrigin := targetOrigins.term (read := second) (spine := other) secondPath underRight
            have below := Nat.lt_of_lt_of_le atLeft.complexity_lt firstPath.complexity_le
            rw [measureL] at below
            have compared := earlier _ below _ _ rfl
              (sourceOrigins.forDescendant (underLeft.trans firstPath))
              (targetOrigins.forDescendant (underRight.trans secondPath))
            intro _ _ _ _ _ _ _ _ sub revised replayL replayR leftValue rightValue
            exact DiagonalValueComparison.atExpected leftOrigin.storedType rightOrigin.storedType
              leftOrigin.conversion types
              (head.comparesWithOrigins other leftOrigin.spine rightOrigin.spine bindings same compared) sub revised replayL replayR leftValue rightValue
        · cases blocked with
          | @neutral _ _ stored plain head =>
            obtain ⟨_, _, other, rfl, underLeft⟩ := ReadsNeutral.matchedTerm head first same.symm source
            let atRight := QuoteDerivation.Child.termNeutral (context := target) (stored := stored) (plain := plain) (read := head)
            let underRight := QuoteDerivation.Descendant.within atRight .root
            have leftOrigin := sourceOrigins.term (read := first) (spine := other) firstPath underLeft
            have rightOrigin := targetOrigins.term (read := .neutral (stored := stored) plain head) (spine := head) secondPath underRight
            have below : (QuoteDerivation.neutral source other).complexity < lhs.complexity := by
              exact Nat.lt_of_lt_of_le (by simp [QuoteDerivation.complexity]) firstPath.complexity_le
            rw [measureL] at below
            have compared := earlier _ below _ _ rfl
              (sourceOrigins.forDescendant (underLeft.trans firstPath))
              (targetOrigins.forDescendant (underRight.trans secondPath))
            intro _ _ _ _ _ _ _ _ sub revised replayL replayR leftValue rightValue
            exact DiagonalValueComparison.atExpected leftOrigin.storedType rightOrigin.storedType
              leftOrigin.conversion types
              (other.comparesWithOrigins head leftOrigin.spine rightOrigin.spine bindings same compared) sub revised replayL replayR leftValue rightValue
  exact prove _ left right rfl source target

/-- Conversion is discharged once the actual saved origins of each
    comparison are available. Earlier judgments justify the synthesized
    types and operands used by those origins. -/
theorem LocalComparisons.ofSpineOrigins {root : TypingDerivation} {available : TypingDerivation → Prop}
    (input : InputOrigin available root)
    (earlier : ∀ {node}, TypingDerivation.Earlier node root → available node)
    (prior : ∀ {node}, available node → LocalComparisons node)
    (origins : ∀ {node left right}, TypingDerivation.Descendant node root → TypingDerivation.Quotes node left right →
      QuotedSpineOrigins left ∧ QuotedSpineOrigins right) :
    LocalComparisons root :=
  LocalComparisons.ofQuotedOrigins input earlier prior (fun path site => by
    obtain ⟨left, right⟩ := origins path site
    exact QuotedComparisons.of_spineOrigins left right)

end Tartlet.Proofs
