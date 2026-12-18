import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace ProjectC.Profiles

/-- A scalar part of the supporting-map argument. -/
theorem normalized_jet {c s v b : ℝ} (hs : 0 ≤ s) (hc : s ≤ c)
    (hv : v ≤ 1) (hb : -(1 - v) ≤ b) :
    c * v - s * b ≤ c := by
  nlinarith [mul_le_mul_of_nonneg_left hb hs,
    mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hv)]

/-- Preservation of a ratio threshold under two positive interpolation weights. -/
theorem chord {x₀ x₁ y₀ y₁ a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (h₀ : t * x₀ < y₀) (h₁ : t * x₁ < y₁) :
    t * (a * x₀ + b * x₁) < a * y₀ + b * y₁ := by
  linarith [mul_lt_mul_of_pos_left h₀ ha, mul_lt_mul_of_pos_left h₁ hb]

/-- Interchanging the two symmetric profiles forces equality. -/
theorem scaling {F : ℝ → ℝ}
    (h : ∀ x y l : ℝ, 1 ≤ x → 1 ≤ y → 1 ≤ l →
      F x - F y ≤ F (l*x) - F (l*y))
    {x l : ℝ} (hx : 1 ≤ x) (hl : 1 ≤ l) :
    F (l*x) - F 1 = (F l - F 1) + (F x - F 1) := by
  have h₁ := h x 1 l hx le_rfl hl
  have h₂ := h 1 x l le_rfl hx hl
  rw [mul_one] at h₁ h₂
  linarith

#print axioms normalized_jet
#print axioms chord
#print axioms scaling
end ProjectC.Profiles
