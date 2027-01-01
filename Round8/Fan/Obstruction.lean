prelude
import Fan
namespace Fan
open Classical Pt
variable (l : Free)
def RowEnd : Region
| a _ => True
| _ => False
def BranchEnd : Region
| b _ => True
| _ => False

theorem closedEnds : Op l (opp RowEnd) ∧ Op l (opp BranchEnd) ∧
    (∀ p, RowEnd p → ¬BranchEnd p) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · exact fun _ e => (e True.intro).elim
  · exact fun _ _ => l.up (l.tail 0) fun _ _ h => False.elim h
  · exact fun _ _ => ⟨0,fun _ _ _ _ h => False.elim h⟩
  · exact fun _ e => (e True.intro).elim
  · intro p
    cases p <;> simp [RowEnd,BranchEnd]

-- Regardless of thresholds, there is an entire branch of incidences
-- inside the neighborhood of the row end.
theorem diagonal (m : Row → Nat) : ∃ v : Branch, ∀ k, m (v.row k) ≤ v.row k v.col := by
  have z : ∃ j, ∀ k, ∃ f : Row, k ≤ f j ∧ m f ≤ f j := by
    apply byContradiction
    intro no
    have h : ∀ j, ∃ k, ∀ f : Row, k≤f j → f j < m f := by
      intro j
      apply byContradiction
      intro u
      apply no
      refine ⟨j,fun k => ?_⟩
      apply byContradiction
      intro e
      exact u ⟨k, fun f t => Nat.lt_of_not_ge fun b => e ⟨f,t,b⟩⟩
    let f := fun j => max j (choose (h j))
    have p : f (m f) < m f :=
      choose_spec (h (m f)) f (by unfold f; omega)
    have q : m f ≤ f (m f) := by change m f ≤ max (m f) _; omega
    omega
  obtain ⟨j,y⟩ := z
  exact ⟨⟨j,fun k => choose (y k),fun k => (choose_spec (y k)).1⟩,
    fun k => (choose_spec (y k)).2⟩

def Normal := ∀ A B : Region, Op l (opp A) → Op l (opp B) →
    (∀ p, A p → ¬B p) → ∃ U V, Op l U ∧ Op l V ∧
      (∀ p, A p → U p) ∧ (∀ p, B p → V p) ∧ ∀ p, U p → ¬V p

theorem nonnormal : ¬Normal l := by
  intro h
  obtain ⟨a',b',dis⟩ := closedEnds l
  obtain ⟨U,V,u,v,hu,hv,s⟩ := h RowEnd BranchEnd a' b' dis
  have z := fun f => u.1 f (hu (a f) True.intro)
  obtain ⟨w,e⟩ := diagonal (fun f => choose (z f))
  obtain ⟨k,i⟩ := l.some (v.2 w (hv (b w) True.intro))
  exact s _ (choose_spec (z (w.row k)) w k rfl (e k)) i

#print axioms diagonal
#print axioms nonnormal
end Fan
