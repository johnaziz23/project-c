prelude
import Labels
import Free
namespace Fan

-- A concrete zero-dimensional formulation, no parameters or hypotheses.
theorem nonnormalQ :
    ∃ O : Region → Prop,
      O (fun _ => True) ∧
      (∀ R : Region → Prop, (∀ U, R U → O U) → O (fun p => ∃ U, R U ∧ U p)) ∧
      (∀ U V, O U → O V → O (fun p => U p ∧ V p)) ∧
      (∀ p q : Pt, p≠q → ∃ D, O D ∧ O (opp D) ∧ D p ∧ ¬D q) ∧
      (∀ U, O U → ∀ p, U p → ∃ D, O D ∧ O (opp D) ∧ D p ∧ ∀ x, D x → U x) ∧
      (∀ C : Region, ∃ D : Nat → Nat → Region,
        (∀ i j, O (D i j) ∧ O (opp (D i j))) ∧
        ∀ p, C p ↔ ∃ i, ∀ j, D i j p) ∧
      ¬ (∀ A B, O (opp A) → O (opp B) → (∀ p, A p → ¬ B p) →
        ∃ U V, O U ∧ O V ∧ (∀ p, A p → U p) ∧ (∀ p, B p → V p) ∧ ∀ p, U p → ¬V p) := by
  obtain ⟨l⟩ := Choice.existsFree
  refine ⟨Op l,top l,union l,fun _ _ => inter l,?_,?_,ambiguous l,nonnormal l⟩
  · intro p q h
    obtain ⟨D,⟨a,b⟩,c,d⟩ := separates l p q h
    exact ⟨D,a,b,c,d⟩
  · intro U h p z
    obtain ⟨D,⟨a,b⟩,c,d⟩ := base l h z
    exact ⟨D,a,b,c,d⟩

#print axioms nonnormalQ
end Fan
