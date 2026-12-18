import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Order.Interval.Set.Basic

namespace ProjectC.Rotation

/-- The radial components at the outer and inner points have opposite signs.
Here d is the derivative in the angle, holding both boundary points fixed. -/
theorem sign_of_rotation {k r ai bi da db d : ℝ}
    (hk : 0 < k) (hr : 0 < r) (ha : 0 < ai) (hb : bi < 0)
    (hda : da < 0) (hdb : 0 < db)
    (hrot : d - k * ai * da - k * bi / r * db = 0) : d < 0 := by
  have h₁ : k * ai * da < 0 := mul_neg_of_pos_of_neg (mul_pos hk ha) hda
  have h₂ : k * bi / r * db < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk hb) hr) hdb
  linarith

/-- Abstract maximum argument. A joint maximum at a positive distance from
the left endpoint admits a better point to its left. No smoothness of M. -/
theorem strict_maximum {α : Type*} (L : ℝ → α → ℝ) (M : ℝ → ℝ)
    {u v : ℝ} (huv : u < v)
    (atLeft : ∀ a, L u a ≤ M u)
    (atRight : ∃ a, L v a = M v)
    (joint : ∃ t ∈ Set.Icc u v, ∃ a, ∀ s ∈ Set.Icc u v, ∀ b, L s b ≤ L t a)
    (improve : ∀ t ∈ Set.Ioc u v, ∀ a, (∀ b, L t b ≤ L t a) →
      ∃ s ∈ Set.Icc u v, L t a < L s a) :
    M v < M u := by
  obtain ⟨t, ht, a, hmax⟩ := joint
  have he : t = u := by
    by_contra h
    obtain ⟨s, hs, hbetter⟩ :=
      improve t ⟨lt_of_le_of_ne ht.1 (Ne.symm h), ht.2⟩ a (hmax t ht)
    exact (not_lt_of_ge (hmax s hs a)) hbetter
  subst t
  obtain ⟨b, hb⟩ := atRight
  have hv : v ∈ Set.Icc u v := ⟨huv.le, le_rfl⟩
  by_contra h
  have hle : L u a ≤ L v b := (atLeft a).trans ((le_of_not_gt h).trans hb.ge)
  obtain ⟨s, hs, hbetter⟩ :=
    improve v ⟨huv, le_rfl⟩ b (fun c => (hmax v hv c).trans hle)
  exact (not_lt_of_ge ((hmax s hs b).trans hle)) hbetter

/-- Squared distance and squared cross ratio in Cartesian coordinates.
The second coordinate of the direction increases on the first quadrant. -/
def d2 (a b : ℝ × ℝ) : ℝ := (a.1-b.1)^2 + (a.2-b.2)^2

noncomputable def score (k q : ℝ) (v a b : ℝ × ℝ) : ℝ :=
  let x := (k + q*v.1, q*v.2)
  let y := (k - q*v.1, -q*v.2)
  d2 a b * d2 x y / (d2 a x * d2 b y)

/-- Target statement only. No proof of this proposition is asserted. -/
def Rainio : Prop :=
  ∀ r k q : ℝ, 0 < r → r < k → k < 1 → 0 < q → q < min (k-r) (1-k) →
  ∀ v w : ℝ × ℝ, d2 v (0,0) = 1 → d2 w (0,0) = 1 →
  0 ≤ v.1 → 0 ≤ w.1 → 0 ≤ v.2 → v.2 < w.2 →
  ∀ a b : ℝ × ℝ, d2 a (0,0) = 1 → d2 b (0,0) = r^2 →
  ∃ c d : ℝ × ℝ, d2 c (0,0) = 1 ∧ d2 d (0,0) = r^2 ∧
    score k q w a b < score k q v c d

#print axioms sign_of_rotation
#print axioms strict_maximum
end ProjectC.Rotation
