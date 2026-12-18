import ProjectC.Spheres
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace ProjectC.Annulus
open Complex
open Real (pi)
open ProjectC.Fold

def dir (u : ℝ) := Complex.exp (u * Complex.I)
def X (k q u : ℝ) : ℂ := k + q * dir u
def Y (k q u : ℝ) : ℂ := k - q * dir u
def coord (k m : ℝ) (z : ℂ) := (z-k)*dir (-m)

lemma unit (u : ℝ) : ‖dir u‖ = 1 := norm_exp_ofReal_mul_I u
lemma plus (u v : ℝ) : dir (u+v) = dir u * dir v := by
  simp only [dir, ofReal_add, add_mul, Complex.exp_add]
lemma height (u : ℝ) : (dir u).im = Real.sin u := exp_ofReal_mul_I_im u
lemma horiz (u : ℝ) : (dir u).re = Real.cos u := exp_ofReal_mul_I_re u

lemma lift_coord (k m : ℝ) (z : ℂ) : ∃ a, coord k m a = z := by
  refine ⟨k + z * dir m, ?_⟩
  simp [coord, mul_assoc, ← plus, show dir 0 = 1 by simp [dir]]

lemma metric (k m : ℝ) (a b : ℂ) :
    ‖a-b‖^2 = sq ((coord k m a).re - (coord k m b).re)
      (coord k m a).im (coord k m b).im := by
  have h : ‖coord k m a - coord k m b‖ = ‖a-b‖ := by
    rw [coord, coord, ← sub_mul, sub_sub_sub_cancel_right, norm_mul, unit, mul_one]
  rw [← h, Complex.sq_norm, normSq_apply, sub_re, sub_im, Fold.sq, pow_two, pow_two]

lemma coords (k q m u : ℝ) :
    coord k m (X k q u) = q * dir (u-m) ∧
    coord k m (Y k q u) = -(q * dir (u-m)) := by
  simp [coord, X, Y, sub_eq_add_neg, plus, mul_assoc, add_comm, add_left_comm]

lemma angle (k q u v : ℝ) (hk : 0 < k) (hq : 0 < q)
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ pi) :
    let m := (u+v)/2
    let f := coord k m
    0 < (f 0).im ∧ 0 < (f (X k q v)).im ∧
    (f (X k q u)).re = (f (X k q v)).re ∧
    (f (X k q u)).im = -(f (X k q v)).im ∧
    (f (Y k q u)).re = (f (Y k q v)).re ∧
    (f (Y k q u)).im = (f (X k q v)).im ∧
    (f (Y k q v)).im = -(f (X k q v)).im := by
  intro m f
  have hm := Real.sin_pos_of_pos_of_lt_pi (show 0 < m by unfold m; linarith)
    (by unfold m; linarith)
  have hd := Real.sin_pos_of_pos_of_lt_pi (show 0 < v-m by unfold m; linarith)
    (by unfold m; linarith)
  constructor
  · simp [f, coord, height, mul_pos hk hm]
  unfold f
  rw [(coords k q m u).1, (coords k q m v).1, (coords k q m u).2, (coords k q m v).2,
    show u-m = -(v-m) by unfold m; ring]
  simp [-neg_sub, height, horiz, mul_pos hq hd]

lemma axes (k m n : ℝ) (hk : 0 ≤ k) (hk' : k < 1) (h : m < n) (hh : n-m < pi)
    (a : ℂ) (ha : ‖a‖ = 1) (hm : (coord k m a).im = 0)
    (hn : (coord k n a).im = 0) : False := by
  have e : coord k m a = coord k n a * dir (n-m) := by
    rw [coord, coord, mul_assoc, ← plus, show -n + (n-m) = -m by ring]
  rw [e, mul_im, hn, height, zero_mul, add_zero] at hm
  have hr := (mul_eq_zero.mp hm).resolve_right
    (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) hh).ne'
  have z : coord k n a = 0 := Complex.ext hr hn
  have d := congrArg norm z
  rw [coord, norm_mul, unit, mul_one, norm_zero, norm_eq_zero, sub_eq_zero] at d
  rw [d, Complex.norm_of_nonneg hk] at ha
  exact hk'.ne ha
end ProjectC.Annulus
