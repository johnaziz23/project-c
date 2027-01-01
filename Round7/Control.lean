prelude
import Refine

namespace Lac

def Range (B : Word) (t : Nat) :=
  ∀ i, 23^(t+1) ≤ Len B i ∧ Len B i ≤ 26^(t+1)

theorem regroup {m : Word} (t : Nat)
    (mBounds : ∀ i, 23^(t+1) ≤ m i ∧ m i ≤ 26^(t+1)) :
    Starts (sums m) ∧ Range (sums m) t := by
  constructor
  · refine ⟨rfl, ?_⟩
    intro i
    have low := Nat.le_trans (powers t).1 (mBounds i).1
    rw [sums]
    exact Nat.add_le_add_left (Nat.le_trans (by decide : 2 ≤ 23) low) _
  · intro i; rw [lens]; exact mBounds i

theorem arbitraryRows (t : Nat) (B : Word) (h : Starts B) (s : Range B t) :
    Nonempty (Code B) := by
  induction t generalizing B with
  | zero => exact ⟨single h.zero s⟩
  | succ t ih =>
    have p := powers t
    have a : ∀ i, ∃ m, 23^(t+1) ≤ m ∧ m ≤ 26^(t+1) ∧ ∃ b, Fit (Len B i) m b := by
      intro i
      have u := s i
      rw [Nat.pow_succ 23 (t+1),Nat.pow_succ 26 (t+1),Nat.mul_comm _ 23,Nat.mul_comm _ 26] at u
      exact pack p.1 p.2 u.1 u.2
    obtain ⟨m,e⟩ := Classical.skolem.mp a
    have f : ∀ i, ∃ b, Fit (Len B i) (m i) b := fun i => (e i).2.2
    obtain ⟨b,f⟩ := Classical.skolem.mp f
    obtain ⟨q,rg⟩ := regroup (m:=m) t (fun i => ⟨(e i).1,(e i).2.1⟩)
    obtain ⟨r,rz,l,_,w⟩ := refineRows h q (b:=b) (by intro i; rw [lens]; exact f i)
    obtain ⟨x⟩ := ih _ q rg
    exact ⟨join h x (single rz w) l⟩

theorem dial (v : Nat) (h : v < 3) : ∃ b, Width b ∧ off b 16 = v := by
  have : v=0 ∨ v=1 ∨ v=2 := by omega
  rcases this with rfl|rfl|rfl
  · exact ⟨25,by unfold Width; decide,by decide⟩
  · exact ⟨23,by unfold Width; decide,by decide⟩
  · exact ⟨24,by unfold Width; decide,by decide⟩

theorem control {B : Word} (h : Starts B) (t : Nat)
    (s : ∀ i, 23^(t+2)+3 ≤ Len B i ∧ Len B i+3 ≤ 26^(t+2))
    (v : Word) (hv : Ternary v) :
    ∃ c : Code B, ∀ i, c.offset (B i+16) = v i := by
  obtain ⟨b,hb⟩ := Classical.skolem.mp (fun i => dial (v i) (hv i))
  have p := powers t
  have a : ∀ i, ∃ m, 23^(t+1) ≤ m ∧ m ≤ 26^(t+1) ∧ Fit (Len B i) m (b i) := by
    intro i
    have u := s i
    rw [Nat.pow_succ 23 (t+1),Nat.pow_succ 26 (t+1),Nat.mul_comm _ 23,Nat.mul_comm _ 26] at u
    exact packFixed p.1 p.2 u.1 u.2 (hb i).1
  obtain ⟨m,e⟩ := Classical.skolem.mp a
  obtain ⟨q,rg⟩ := regroup (m:=m) t (fun i => ⟨(e i).1,(e i).2.1⟩)
  obtain ⟨r,rz,l,f,w⟩ := refineRows h q (b:=b) (by intro i; rw [lens]; exact (e i).2.2)
  obtain ⟨x⟩ := arbitraryRows t _ q rg
  refine ⟨join h x (single rz w) l,?_⟩
  intro i
  have i16 : 16 < Len r (sums m i) := Nat.lt_of_lt_of_le (by decide) (w _).1
  have cell : Cell r (B i+16) (sums m i) := by
    unfold Cell
    rw [← l]
    unfold Len at i16
    clear s a p e rg; omega
  rw [join_at h x (single rz w) l i _ cell,←l,single_at rz w _ _ i16,
    f,(hb i).2,Nat.mod_eq_of_lt (hv i)]
end Lac
