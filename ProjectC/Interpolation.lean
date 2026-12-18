import ProjectC.Classification

namespace ProjectC.Profiles

/-- All-level preservation under positive two-point interpolation.
The target profile may lie above its interpolant. -/
def Interpolates (F : ℝ → ℝ) : Prop :=
  ∀ x y u v a b z μ : ℝ, 1 ≤ x → 1 ≤ y → 1 ≤ u → 1 ≤ v →
    0 < a → 0 < b → 1 ≤ a*x + b*u → 1 ≤ z → a*y + b*v ≤ z →
    F x - F y < μ → F u - F v < μ → F (a*x+b*u) - F z < μ

theorem interpolation_iff (F : ℝ → ℝ) (inc : StrictMonoOn F (Set.Ici 1)) :
    Interpolates F ↔ ∃ a : ℝ, 0 < a ∧ ∀ x : ℝ, 1 ≤ x → F x = a * Real.log x + F 1 := by
  constructor
  · intro h
    apply (symmetric_test F inc).mp
    intro x y l hx hy hl
    have pl := zero_lt_one.trans_le hl
    let a := 1 / (2*l)
    have pa : 0 < a := by unfold a; positivity
    have eq (t : ℝ) : a * (l*t) + a * (l*t) = t := by unfold a; field_simp; ring
    by_contra! bad
    have e := h (l*x) (l*y) (l*x) (l*y) a a y (F x - F y)
      (one_le_mul_of_one_le_of_one_le hl hx) (one_le_mul_of_one_le_of_one_le hl hy)
      (one_le_mul_of_one_le_of_one_le hl hx) (one_le_mul_of_one_le_of_one_le hl hy)
      pa pa (by rw [eq]; exact hx) hy (eq y).le bad bad
    rw [eq] at e
    exact lt_irrefl _ e
  · rintro ⟨c, hc, f⟩ x y u v a b z μ hx hy hu hv ha hb hw hz hcomp p q
    have test (s t : ℝ) (hs : 1 ≤ s) (ht : 1 ≤ t) :
        F s - F t < μ ↔ Real.exp (-(μ/c))*s < t := by
      rw [f s hs, f t ht, ← Real.log_lt_log_iff
        (mul_pos (Real.exp_pos _) (zero_lt_one.trans_le hs)) (zero_lt_one.trans_le ht),
        Real.log_mul (Real.exp_pos _).ne' (zero_lt_one.trans_le hs).ne', Real.log_exp]
      rw [show -(μ/c) + Real.log s < Real.log t ↔ Real.log s - Real.log t < μ/c by
        constructor <;> intro e <;> linarith, lt_div_iff₀ hc]
      constructor <;> intro h <;> linarith
    exact (test _ _ hw hz).mpr ((chord ha hb ((test x y hx hy).mp p)
      ((test u v hu hv).mp q)).trans_le hcomp)

#print axioms interpolation_iff
end ProjectC.Profiles
