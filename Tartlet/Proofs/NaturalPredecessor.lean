import Tartlet.Proofs.TypeValidity

/-!
# Denotation of the predecessor in a successor induction

The step of a predecessor computation returns its first argument.
Running it on a denoted successor recovers the actual predecessor,
including any neutral stored in that predecessor.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

private theorem predecessorRun {target : Value n} (run : Inducts target motive base step level value)
    (saved : Environment n slots) :
    ∃ result, Inducts target (.lam (.syntax saved .nat)) .zero
      (.lam (.syntax saved (.lam (.var 1)))) 0 result :=
  match run with
  | .zero => ⟨_, .zero⟩
  | .neutral _ _ => ⟨_, .neutral (.beta .nat) (.beta .nat)⟩
  | .add1 _ hypothesis _ => by
    obtain ⟨_, recursive⟩ := predecessorRun hypothesis saved
    exact ⟨_, .add1 (.beta (.lam _)) recursive (.beta (.var 1))⟩
termination_by structural run

/-- The recursive induction derivation supplies the computation on the
    predecessor. Its denotation comes from evaluating the predecessor
    function at the original successor. -/
theorem _root_.Tartlet.Semantics.Inducts.denotesPredecessor {context : SemanticContext n} {k : Value n}
    (run : Inducts k motive base step level value) (successor : Denotes context .nat (.add1 k)) :
    Denotes context .nat k := by
  let lexical := SemanticContext.empty.bind .nat
  let saved : Environment n 1 := .extend .empty (.add1 k)
  have wellFormed : Context.WellFormed (.bind .empty .nat) lexical :=
    .bind .empty (.type .nat .nat)
  have captured : Instantiates context (.bind .empty .nat) saved :=
    .bind .empty .nat successor
  let lexicalMotive : Value 1 := .lam (.syntax lexical.values .nat)
  have formMotive : FormsFamily lexical (.lam .nat) .nat (.lam .nat) lexicalMotive 0 :=
    .lam (.type .nat .nat)
  have natural {scope : Nat} : Conversion.TypesAgree (.nat : Value scope) .nat :=
    Conversion.TypesAgree.refl .nat
  have step : Checks lexical (.lam (.lam (.var 1))) (indNatStepType lexicalMotive) (.lam (.lam (.var 1))) :=
    .lam (.beta (.pi _ (.app (.var 1) (.var 0) (.beta .nat))))
      (.lam (.beta (.app (.var 2) (.add1 (.var 1)) (.beta .nat))) (.conv (.var 1) natural))
  have induction : Synthesizes lexical (.indNat (.var 0) (.lam .nat) .zero (.lam (.lam (.var 1))))
      (.indNat (.var 0) (.lam .nat) .zero (.lam (.lam (.var 1))) 0) .nat :=
    .indNat (.conv (.var 0) natural) formMotive (.beta .nat) .zero step (.var 0) (.beta .nat)
  obtain ⟨_, recursive⟩ := predecessorRun run saved
  have evaluated : Evaluates saved (.indNat (.var 0) (.lam .nat) .zero (.lam (.lam (.var 1))) 0) k :=
    .indNat 0 (.var 0) (.lam _) .zero (.lam _) (.add1 (.beta (.lam _)) recursive (.beta (.var 1)))
  exact .instantiated wellFormed captured (.type .nat .nat) (.conv induction natural) .nat evaluated

end Tartlet.Proofs
