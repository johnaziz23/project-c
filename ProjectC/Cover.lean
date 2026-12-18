import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace ProjectC.Cover

/-- Distance comparison under a cover, with a common segment for all target lifts.
The input convexity theorem and geometric lifting properties are hypotheses. -/
theorem project_segment {X U B : Type*} (p : U → X)
    (s t : X → ℝ) (S : U → ℝ) (T : U → B → ℝ)
    (join : U → U → ℝ → U) (localGeo : (ℝ → X) → Prop) (μ : ℝ)
    (lift : ∀ x, ∃ u, p u = x ∧ S u = s x)
    (source : ∀ u, s (p u) ≤ S u)
    (target : ∀ u b, t (p u) ≤ T u b)
    (attain : ∀ u, ∃ b, T u b = t (p u))
    (ends : ∀ u v, join u v 0 = u ∧ join u v 1 = v)
    (project : ∀ u v, localGeo (p ∘ join u v))
    (disk : ∀ u v b, S u - T u b < μ → S v - T v b < μ →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 → S (join u v r) - T (join u v r) b < μ)
    (x y : X) (hx : s x - t x < μ) (hy : s y - t y < μ) :
    ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧ localGeo γ ∧
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 → s (γ r) - t (γ r) < μ := by
  obtain ⟨u, rfl, hu⟩ := lift x
  obtain ⟨v, rfl, hv⟩ := lift y
  refine ⟨p ∘ join u v, congrArg p (ends u v).1, congrArg p (ends u v).2,
    project u v, ?_⟩
  intro r hr hr'
  obtain ⟨b, hb⟩ := attain (join u v r)
  have e := disk u v b (by linarith [target u b]) (by linarith [target v b]) r hr hr'
  simp only [Function.comp_apply]
  linarith [source (join u v r)]

/-- At equal height the translate +1 uniquely minimizes squared displacement. -/
theorem nearest_shift (n : ℤ) (hn : n ≠ 1) :
    (2/5 : ℝ)^2 < ((n:ℝ) - 3/5)^2 := by
  by_cases h : n ≤ 0
  · have z : (n:ℝ) ≤ 0 := by exact_mod_cast h
    nlinarith [sq_nonneg (n:ℝ)]
  · have z : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    nlinarith [sq_nonneg ((n:ℝ)-2)]

/-- Upper half-plane cosh-distance squared on every lift of the separating
vertical line is at least 5/4. The bound holds at every positive height. -/
theorem vertical_line (n : ℤ) (y : ℝ) (hy : 0 < y) :
    (5:ℝ)/4 ≤ ((((n:ℝ)+1/2)^2 + y^2 + 1) / (2*y))^2 := by
  have a : (1:ℝ)/4 ≤ ((n:ℝ)+1/2)^2 := by
    by_cases h : n < 0
    · have e : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      nlinarith [sq_nonneg ((n:ℝ)+1)]
    · have e : 0 ≤ (n:ℝ) := by exact_mod_cast le_of_not_gt h
      nlinarith [sq_nonneg (n:ℝ)]
  rw [div_pow, le_div_iff₀ (by positivity)]
  have b := pow_le_pow_left₀ (show (0:ℝ) ≤ y^2 + 5/4 by positivity)
    (show y^2 + 5/4 ≤ ((n:ℝ)+1/2)^2 + y^2 + 1 by linarith) 2
  nlinarith [sq_nonneg (y^2-5/4)]

#print axioms project_segment
#print axioms nearest_shift
#print axioms vertical_line
end ProjectC.Cover
