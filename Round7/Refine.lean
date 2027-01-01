prelude
import Expand

namespace Lac

def Fit (n m b : Nat) := Width b ∧ b + 23*(m-1) ≤ n ∧ n ≤ b + 26*(m-1)

def cut (n m b j : Nat) :=
  if j=0 then 0 else b + 23*(j-1) + min (3*(j-1)) (n-(b+23*(m-1)))

theorem cutEnd {n m b} (f : Fit n m b) (p : m ≥ 2) : cut n m b m = n := by
  unfold Fit at f
  unfold cut
  split <;> omega

theorem cutNext {n m b} (f : Fit n m b) {j} (_h : j < m) :
    Width (cut n m b (j+1) - cut n m b j) := by
  unfold Fit Width at f
  unfold Width cut
  split <;> split <;> omega

theorem refineRows {B Q b : Word} (h : Starts B) (q : Starts Q)
    (fit : ∀ i, Fit (Len B i) (Len Q i) (b i)) :
    ∃ R, R 0 = 0 ∧ (∀ i, R (Q i) = B i) ∧ (∀ i, Len R (Q i) = b i) ∧
      (∀ j, Width (Len R j)) := by
  let c := fun i => cut (Len B i) (Len Q i) (b i)
  let R := fun u => B (idx q u) + c (idx q u) (u-Q (idx q u))
  have atLeft : ∀ i, R (Q i) = B i := by
    intro i
    have e : idx q (Q i) = i :=
      q.unique (atIdx q _) ⟨Nat.le_refl _,by have := q.grow i; omega⟩
    unfold R
    rw [e]
    simp [c,cut]
  have part : ∀ i j, j ≤ Len Q i → R (Q i+j) = B i+c i j := by
    intro i j hj
    by_cases a : j = Len Q i
    · subst j
      rw [q.plus,atLeft]
      have m : Len Q i ≥ 2 := by have := q.grow i; unfold Len; omega
      unfold c
      rw [cutEnd (fit i) m,h.plus]
    · have e : idx q (Q i+j) = i :=
        q.unique (atIdx q _) (by have := q.plus i; unfold Cell; omega)
      unfold R
      rw [e,Nat.add_sub_cancel_left]
  refine ⟨R,?_,atLeft,?_,?_⟩
  · have := atLeft 0
    rw [q.zero,h.zero] at this
    exact this
  · intro i
    have m : Len Q i ≥ 2 := by have := q.grow i; unfold Len; omega
    unfold Len
    rw [part i 1 (by omega),atLeft]
    simp [c,cut]; omega
  · intro u
    obtain ⟨i,a,d⟩ := q.cell u
    have j : u-Q i < Len Q i := by unfold Len; omega
    have l := part i (u-Q i) (by omega)
    have r := part i (u-Q i+1) j
    rw [show Q i+(u-Q i)=u by omega] at l
    rw [show Q i+(u-Q i+1)=u+1 by omega] at r
    unfold Len
    rw [l,r]
    have k := cutNext (fit i) j
    unfold c
    unfold Width at k ⊢
    omega

def sums (m : Word) : Word
  | 0 => 0
  | i+1 => sums m i + m i

theorem lens (m : Word) (i) : Len (sums m) i = m i := by
  unfold Len
  rw [sums, Nat.add_sub_cancel_left]

theorem powers (t : Nat) : 23 ≤ 23^(t+1) ∧ 23^(t+1) ≤ 26^(t+1) := by
  constructor
  · induction t with
    | zero => decide
    | succ t ih => rw [Nat.pow_succ]; exact Nat.le_trans ih (by simpa using Nat.mul_le_mul_left (23^(t+1)) (by decide : 1 ≤ 23))
  · exact Nat.pow_le_pow_left (by decide) _

theorem pack {n l h : Nat} (pos : 23 ≤ l) (lm : l ≤ h) (lo : 23*l ≤ n) (hi : n ≤ 26*h) :
    ∃ m, l ≤ m ∧ m ≤ h ∧ ∃ b, Fit n m b := by
  let m := min (n/23) h
  have a : l ≤ m := by unfold m; omega
  have e : m ≤ h := by unfold m; omega
  have f : 23*m ≤ n ∧ n ≤ 26*m := by unfold m; omega
  refine ⟨m,a,e,min 26 (n-23*(m-1)),?_⟩
  unfold Fit Width
  omega

theorem packFixed {n l h b : Nat} (pos : 23 ≤ l) (lh : l ≤ h)
    (lo : 23*l+3 ≤ n) (hi : n+3 ≤ 26*h) (w : Width b) :
    ∃ m, l ≤ m ∧ m ≤ h ∧ Fit n m b := by
  unfold Width at w
  let m := min ((n-b)/23+1) h
  refine ⟨m,?_,?_,?_⟩
  · unfold m; omega
  · unfold m; omega
  · unfold Fit Width m; omega

end Lac
