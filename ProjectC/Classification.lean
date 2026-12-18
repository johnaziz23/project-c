import ProjectC.Profiles
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

namespace ProjectC.Profiles

theorem linear_on_ray (g : ℝ → ℝ) (zero : g 0 = 0)
    (mono : ∀ x y, 0 ≤ x → x ≤ y → g x ≤ g y)
    (add : ∀ x y, 0 ≤ x → 0 ≤ y → g (x+y) = g x + g y)
    (x : ℝ) (hx : 0 ≤ x) : g x = g 1 * x := by
  have scale (n : ℕ) (y : ℝ) (hy : 0 ≤ y) : g (n*y) = n*g y := by
    induction n with
    | zero => simp [zero]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add _ _ (by positivity) hy, ih, add_mul, one_mul]
  have nat (n : ℕ) : g n = n*g 1 := by simpa using scale n 1 zero_le_one
  have nonneg : 0 ≤ g 1 := zero ▸ mono 0 1 le_rfl zero_le_one
  by_contra h
  obtain ⟨n, hn⟩ := exists_nat_gt (g 1 / |g x - g 1*x|)
  have hp := abs_pos.mpr (sub_ne_zero.mpr h)
  have big := (div_lt_iff₀ hp).mp hn
  let m := ⌊(n:ℝ)*x⌋₊
  have lo : (m:ℝ) ≤ n*x := Nat.floor_le (by positivity)
  have hi : (n:ℝ)*x < m+1 := Nat.lt_floor_add_one _
  have a := mono m (n*x) (by positivity) lo
  have b := mono (n*x) (↑(m+1 : ℕ)) (by positivity) (by push_cast; exact hi.le)
  rw [nat, scale n x hx] at a
  rw [nat, scale n x hx, Nat.cast_succ] at b
  rcases le_total 0 (g x - g 1*x) with e | e
  · rw [abs_of_nonneg e] at big
    nlinarith [mul_le_mul_of_nonneg_right lo nonneg]
  · rw [abs_of_nonpos e] at big
    nlinarith [mul_le_mul_of_nonneg_right hi.le nonneg]

/-- Complete classification of the symmetric-profile test, without continuity. -/
theorem symmetric_test (F : ℝ → ℝ) (inc : StrictMonoOn F (Set.Ici 1)) :
    (∀ x y l : ℝ, 1 ≤ x → 1 ≤ y → 1 ≤ l →
      F x - F y ≤ F (l*x) - F (l*y)) ↔
    ∃ a : ℝ, 0 < a ∧ ∀ x : ℝ, 1 ≤ x → F x = a * Real.log x + F 1 := by
  constructor
  · intro h
    let g := fun t => F (Real.exp t) - F 1
    refine ⟨g 1, sub_pos.mpr (inc (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (Real.one_le_exp_iff.mpr zero_le_one))
      (Real.one_lt_exp_iff.mpr zero_lt_one)), ?_⟩
    intro x hx
    have e := linear_on_ray g (by simp [g])
      (fun u v hu huv => sub_le_sub (inc.monotoneOn (Real.one_le_exp_iff.mpr hu)
        (Real.one_le_exp_iff.mpr (hu.trans huv)) (Real.exp_le_exp.mpr huv)) le_rfl)
      (fun u v hu hv => by
        unfold g
        rw [Real.exp_add]
        exact scaling h (Real.one_le_exp_iff.mpr hv) (Real.one_le_exp_iff.mpr hu))
      (Real.log x) (Real.log_nonneg hx)
    unfold g at *
    rw [Real.exp_log (zero_lt_one.trans_le hx)] at e
    linarith
  · rintro ⟨a, _, eq⟩ x y l hx hy hl
    have pl := zero_lt_one.trans_le hl
    rw [eq x hx, eq y hy, eq _ (one_le_mul_of_one_le_of_one_le hl hx),
      eq _ (one_le_mul_of_one_le_of_one_le hl hy),
      Real.log_mul pl.ne' (zero_lt_one.trans_le hx).ne',
      Real.log_mul pl.ne' (zero_lt_one.trans_le hy).ne']
    exact le_of_eq (by ring)

#print axioms linear_on_ray
#print axioms symmetric_test
end ProjectC.Profiles
