import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace ProjectC.Triangular

def Works (n k : ℕ) : Prop :=
  0 < k ∧ ∃ a b : ℕ,
    (n+k = a^2 ∧ n*k = b*(b+1)/2) ∨ (n*k = a^2 ∧ n+k = b*(b+1)/2)

lemma twice (b : ℕ) : 2*(b*(b+1)/2) = b*(b+1) := by
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd b with h|h
  · exact dvd_mul_of_dvd_left h.two_dvd _
  · exact dvd_mul_of_dvd_right (h.add_one).two_dvd _

/-- Four entire progressions obstruct both orientations of the problem. -/
def Blocked (r : ZMod 49) : Prop := ∀ a b : ZMod 49,
    (2*r*(a^2-r) ≠ b*(b+1)) ∧
    (2*(r*r + a^2) ≠ r*(b*(b+1)))

set_option maxHeartbeats 16000000 in
lemma obstruction : Blocked 13 ∧ Blocked 20 ∧ Blocked 34 ∧ Blocked 41 := by
  unfold Blocked
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor <;> decide +kernel

theorem progression (n k : ℕ)
    (hn : n % 49 = 13 ∨ n % 49 = 20 ∨ n % 49 = 34 ∨ n % 49 = 41) :
    ¬Works n k := by
  rintro ⟨_,a,b,h⟩
  have e : Blocked (n : ZMod 49) := by
    rw [← ZMod.natCast_mod n 49]
    obtain ⟨ha,hb,hc,hd⟩ := obstruction
    rcases hn with t|t|t|t <;> rw [t] <;> norm_num <;> assumption
  have ht : 2*((↑(b*(b+1)/2 : ℕ)) : ZMod 49) = (b : ZMod 49)*(b+1) := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → ZMod 49) (twice b)
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [← h₂] at ht
    have h' : (n : ZMod 49)+k = (a : ZMod 49)^2 := by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using congrArg (Nat.cast : ℕ → ZMod 49) h₁
    push_cast at ht
    apply (e a b).1
    rw [← h']
    linear_combination ht
  · rw [← h₂] at ht
    have h' : (n : ZMod 49)*k = (a : ZMod 49)^2 := by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using congrArg (Nat.cast : ℕ → ZMod 49) h₁
    push_cast at ht
    apply (e a b).2
    rw [← h']
    linear_combination (n : ZMod 49) * ht

/-- A401860 has infinitely many -1 entries, equivalently A402168 is infinite. -/
theorem A401860 : {n : ℕ | 0 < n ∧ ¬ ∃ k, Works n k}.Infinite := by
  apply (Set.infinite_range_of_injective (f := fun t : ℕ => 49*t+13)
    (by intro i j h; dsimp at h; omega)).mono
  rintro _ ⟨t,rfl⟩
  change 0 < 49*t + 13 ∧ ¬ ∃ k, Works (49*t+13) k
  exact ⟨by omega, fun ⟨k,h⟩ => progression _ k (.inl (by omega)) h⟩

#print axioms A401860
end ProjectC.Triangular
