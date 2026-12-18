import ProjectC.Chung
import ProjectC.Halving

namespace Reader
open ProjectC.Chung

/-- Read m even-index Fibonacci digits from the top down. A true flag
means a previous 2 still needs a separating 0 before another 2 is allowed.
The last two parameters are the value and the digit sum. -/
inductive Rep : ℕ → Bool → ℕ → ℕ → Prop where
  | nil (b) : Rep 0 b 0 0
  | zero {m n s} (b) : Rep m false n s → Rep (m+1) b n s
  | one {m n s b} : Rep m b n s → Rep (m+1) b (F (m+1)+n) (1+s)
  | two {m n s} : Rep m true n s → Rep (m+1) false (2*F (m+1)+n) (2+s)

def cap (m : ℕ) (b : Bool) := if b then Nat.fib (2*m+1) else F (m+1)

lemma cap_succ (m : ℕ) :
    cap (m+1) true = F (m+1) + cap m true ∧
    cap (m+1) false = F (m+1)*2 + cap m true ∧ cap m true ≤ F (m+1) := by
  simp only [cap, if_true, Bool.false_eq_true, if_false]
  refine ⟨?_,split m,Nat.fib_mono (by omega)⟩
  rw [show 2*(m+1)+1 = 2*m+1+2 by omega,Nat.fib_add_two,
    show 2*m+1+1 = 2*(m+1) by omega,add_comm]
  rfl

theorem greedy_iff (m n s : ℕ) (b : Bool) :
    Rep m b n s ↔ n < cap m b ∧ ds m n = s := by
  induction m generalizing n s b with
  | zero =>
    have e : cap 0 b = 1 := by cases b <;> decide
    rw [e,ds]
    constructor
    · intro h; cases h; exact ⟨by decide,rfl⟩
    · rintro ⟨h,rfl⟩; rw [show n = 0 by omega]; exact .nil b
  | succ m ih =>
    obtain ⟨e,g,a⟩ := cap_succ m
    have low : cap m false = F (m+1) := rfl
    have upper : cap m b ≤ F (m+1) := by cases b; exact le_of_eq low; exact a
    constructor
    · intro h
      cases h with
      | zero b t =>
        obtain ⟨u,v⟩ := (ih _ _ _).mp t
        rw [low] at u
        exact ⟨by cases b <;> omega, (small m _ u).trans v⟩
      | one t =>
        obtain ⟨u,v⟩ := (ih _ _ _).mp t
        have z := block m 1 _ (u.trans_le upper)
        rw [mul_one,v] at z
        exact ⟨by cases b <;> omega,z⟩
      | two t =>
        obtain ⟨u,v⟩ := (ih _ _ _).mp t
        have z := block m 2 _ (u.trans_le a)
        rw [mul_comm _ 2,v] at z
        exact ⟨by omega,z⟩
    · rintro ⟨h,rfl⟩
      by_cases r : n < F (m+1)
      · rw [small _ _ r]
        exact .zero b ((ih _ _ false).mpr ⟨r,rfl⟩)
      by_cases t : n < F (m+1)*2
      · have u : n-F (m+1) < cap m b := by cases b <;> omega
        have z := block m 1 _ (u.trans_le upper)
        rw [mul_one, Nat.add_sub_of_le (by omega)] at z
        rw [z]
        have w := Rep.one ((ih _ _ b).mpr ⟨u,rfl⟩)
        rw [Nat.add_sub_of_le (by omega)] at w
        exact w
      cases b with
      | true => omega
      | false =>
        have u : n-F (m+1)*2 < cap m true := by omega
        have z := block m 2 _ (u.trans_le a)
        rw [Nat.add_sub_of_le (by omega)] at z
        rw [z]
        have w := Rep.two ((ih _ _ true).mpr ⟨u,rfl⟩)
        rw [mul_comm 2, Nat.add_sub_of_le (by omega)] at w
        exact w

theorem no_six (x : ℕ) : ∃ j : ℕ, x ≤ j ∧ j ≤ x+5 ∧
    ¬ ∃ m s, Rep m false j s ∧ s ∣ j := by
  obtain ⟨j,l,h,bad⟩ := A381585 x
  refine ⟨j,l,h,?_⟩
  rintro ⟨m,s,rep,d⟩
  obtain ⟨u,rfl⟩ := (greedy_iff _ _ _ _).mp rep
  rw [stable m j u] at d
  exact bad d

#print axioms no_six
#print axioms ProjectC.Halving.reachable
end Reader
