import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

section PhaseCore
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace
namespace Spectral

scoped instance : Measure.IsNegInvariant (volume : Measure ℝ) := by
  constructor
  change Measure.map (fun x : ℝ => -x) volume = volume
  simp

variable {𝕜 : Type} [RCLike 𝕜]

def ac (f : ℝ → 𝕜) (t : ℝ) := ∫ x, star (f x) * f (x+t)

lemma ac_convolution (f : ℝ → 𝕜) (sym : ∀ x, f (-x) = star (f x)) (t : ℝ) :
    ac f t = ∫ x, f x * f (t-x) := by
  rw [← integral_neg_eq_self (fun x => f x * f (t-x)) volume]
  unfold ac
  simp only [sym, sub_neg_eq_add, add_comm t]

lemma ac_int (f : ℝ → 𝕜) (h : MemLp f 2) (t : ℝ) :
    Integrable (fun x => star (f x) * f (x+t)) := by
  have h' : MemLp (fun x => star (f x)) 2 := by
    exact h.norm.mono' h.aestronglyMeasurable.star (by filter_upwards with x; simp)
  exact h'.integrable_mul (h.comp_measurePreserving (measurePreserving_add_right volume t))

lemma ac_regular (f : ℝ → 𝕜) (h : MemLp f 2) :
    Continuous (ac f) ∧ ∃ C : ℝ, ∀ t, ‖ac f t‖ ≤ C := by
  let a := h.toLp f
  let g : ℝ → C(ℝ, ℝ) := fun t => ⟨fun x => x+t, continuous_id.add continuous_const⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry _ (by
    exact continuous_snd.add continuous_fst)
  have hp : ∀ t, MeasurePreserving (g t) volume volume :=
    fun t => measurePreserving_add_right volume t
  let b := fun t => Lp.compMeasurePreserving (g t) (hp t) a
  have hb : Continuous b :=
    (continuous_const (y := a)).compMeasurePreservingLp hg hp (by simp)
  have ee : ac f = fun t => ⟪a, b t⟫_𝕜 := by
    funext t
    rw [L2.inner_def]
    apply integral_congr_ae
    have e : a =ᵐ[volume] f := h.coeFn_toLp
    have eb : ⇑(b t) =ᵐ[volume] f ∘ g t :=
      (Lp.coeFn_compMeasurePreserving a (hp t)).trans
        ((hp t).quasiMeasurePreserving.ae e)
    filter_upwards [e, eb] with x hx hy
    rw [RCLike.inner_apply', hx, hy]
    rfl
  rw [ee]
  refine ⟨continuous_const.inner hb, ‖a‖ * ‖a‖, fun t => ?_⟩
  simpa only [b, Lp.norm_compMeasurePreserving] using norm_inner_le_norm (𝕜 := 𝕜) a (b t)

end Spectral
end
end PhaseCore

section RealCon
open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section
namespace Spectral

def auto (A : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, A y * A (x-y)

lemma auto_reg (A : ℝ → ℝ) (h : MemLp A 2) (he : ∀ x, A (-x) = A x) :
    Continuous (auto A) ∧ ∃ C : ℝ, ∀ x, |auto A x| ≤ C := by
  have eq : auto A = ac A := funext fun t => (ac_convolution A he t).symm
  simpa only [eq,Real.norm_eq_abs] using ac_regular A h

lemma auto_integrable (A : ℝ → ℝ) (hi : Integrable A) :
    Integrable (auto A) := by
  exact hi.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hi

lemma auto_sq (A : ℝ → ℝ) (hi : Integrable A) (h : MemLp A 2)
    (he : ∀ x, A (-x) = A x) :
    Integrable (fun x => (auto A x)^2) := by
  obtain ⟨hc,C,hC⟩ := auto_reg A h he
  apply ((auto_integrable A hi).norm.const_mul C).mono' (hc.pow 2).aestronglyMeasurable
  filter_upwards with x
  rw [norm_pow,sq,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _)

lemma not_zero (A : ℝ → ℝ) (hn : ∫ x, x^2*(A x)^2 = 1) :
    ¬ A =ᵐ[volume] (0 : ℝ → ℝ) := by
  intro hh
  have eq : (fun x => x^2*(A x)^2) =ᵐ[volume] (0 : ℝ → ℝ) := by
    filter_upwards [hh] with x hx
    simp [hx]
  have h0 := integral_congr_ae eq
  simp [hn] at h0

lemma auto_pos (A : ℝ → ℝ) (h : MemLp A 2) (he : ∀ x, A (-x) = A x)
    (hn : ∫ x, x^2*(A x)^2 = 1) : 0 < auto A 0 := by
  have h2 := h.integrable_mul h
  have a0 : auto A 0 = ∫ x, A x * A x := by simp [auto, he]
  rw [a0]
  have hnn : 0 ≤ (fun x => A x * A x) := fun x => mul_self_nonneg _
  refine lt_of_le_of_ne (integral_nonneg hnn) ?_
  intro eq
  have zz := (integral_eq_zero_iff_of_nonneg hnn h2).mp eq.symm
  apply not_zero A hn
  filter_upwards [zz] with x hx
  exact mul_self_eq_zero.mp hx

lemma auto_energy (A : ℝ → ℝ) (hi : Integrable A) (h : MemLp A 2)
    (he : ∀ x, A (-x) = A x) (hn : ∫ x, x^2*(A x)^2 = 1) :
    0 < ∫ x, (auto A x)^2 :=
  integral_pos_of_integrable_nonneg_nonzero
    ((auto_reg A h he).1.pow 2) (auto_sq A hi h he) (fun _ => sq_nonneg _)
    (pow_ne_zero 2 (auto_pos A h he hn).ne')

end Spectral
end
end RealCon

section Major
open MeasureTheory Filter Set Topology
noncomputable section
namespace Spectral

def energy (F : ℝ → ℂ) := ∫ x, x^2 * ‖F x‖^2
def objective (F : ℝ → ℂ) := ∫ t, ‖∫ x, F x * F (t-x)‖^2

structure Allowed (F : ℝ → ℂ) : Prop where
  m : Measurable F
  i : Integrable F
  l : MemLp F 2
  herm : ∀ x, F (-x) = star (F x)
  gap : ∀ x, |x| < 1 → F x = 0
  w : Integrable (fun x => x^2 * ‖F x‖^2)

end Spectral
end
end Major

section Align
open MeasureTheory Filter Set Topology
open scoped ENNReal ComplexConjugate
noncomputable section
namespace Spectral

/-- Equality in the complex integral triangle inequality forces a single phase. -/
theorem align (g : ℝ → ℂ) (h : Integrable g)
    (e : ‖∫ x, g x‖ = ∫ x, ‖g x‖) :
    ∃ c : ℂ, ∀ᵐ x : ℝ, c * g x = (‖g x‖ : ℂ) := by
  let z := ∫ x, g x
  obtain ⟨c,hc,hz⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ c*z = (‖z‖ : ℂ) := by
    by_cases z0 : z = 0
    · exact ⟨1, by simp, by simp [z0]⟩
    refine ⟨↑‖z‖ / z, ?_, div_mul_cancel₀ _ z0⟩
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr z0)]
  have hcint := h.const_mul c
  have le : (fun x => (c * g x).re) ≤ᵐ[volume] fun x => ‖g x‖ := by
    filter_upwards with x
    simpa [norm_mul,hc] using Complex.re_le_norm (c * g x)
  have he : ∫ x, (c * g x).re = ∫ x, ‖g x‖ := by
    change (∫ x, RCLike.re (c * g x)) = _
    rw [integral_re hcint, integral_const_mul, ← e]
    change (c * z).re = ‖z‖
    rw [hz, Complex.ofReal_re]
  refine ⟨c, ?_⟩
  filter_upwards [(integral_eq_iff_of_ae_le hcint.re h.norm le).mp he] with x hx
  change (c * g x).re = ‖g x‖ at hx
  have hi : (c*g x).im = 0 := Complex.abs_re_eq_norm.mp (by
    rw [hx, abs_of_nonneg (norm_nonneg _), norm_mul,hc,one_mul])
  exact Complex.ext hx hi

def unitPart (f : ℝ → ℂ) (x : ℝ) : ℂ := f x / ↑‖f x‖

lemma normal_mul {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (e : c * (star a * b) = ↑‖star a * b‖) :
    b / (‖b‖ : ℂ) = c⁻¹ * (a / (‖a‖ : ℂ)) := by
  rw [norm_mul,norm_star,Complex.ofReal_mul] at e
  have na : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr ha)
  have nb : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hb)
  have nc : c ≠ 0 := fun hc => (mul_ne_zero na nb) (e.symm.trans (by rw [hc,zero_mul]))
  have nm : a * star a = (‖a‖ : ℂ)^2 := by
    change a * conj a = _
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  apply mul_left_cancel₀ nc
  rw [mul_inv_cancel_left₀ nc]
  rw [← mul_div_assoc, div_eq_div_iff nb na]
  apply mul_left_cancel₀ na
  calc
    _ = (a * star a) * (c*b) := by rw [nm]; ring
    _ = a * (c * (star a*b)) := by ring
    _ = _ := by rw [e]; ring

lemma ac_shift (f : ℝ → ℂ) (h2 : MemLp f 2)
    (hpos : ∀ᵐ x : ℝ, 1 < |x| → 0 < ‖f x‖)
    (he : ∀ t, ‖ac f t‖ = ac (fun x => ‖f x‖) t) (t : ℝ) :
    ∃ c : ℂ, ∀ᵐ x : ℝ, 1 < |x| → 1 < |x+t| →
        unitPart f (x+t) = c * unitPart f x := by
  obtain ⟨c,hc⟩ := align _ (ac_int f h2 t) (by
    simpa only [ac, norm_mul, norm_star, star_trivial] using he t)
  refine ⟨c⁻¹, ?_⟩
  filter_upwards [hc,hpos,(measurePreserving_add_right volume t).quasiMeasurePreserving.ae hpos]
    with x eq hx hy
  intro ex ey
  exact normal_mul (norm_pos_iff.mp (hx ex)) (norm_pos_iff.mp (hy ey)) eq
end Spectral
end
end Align

section Modulus
open MeasureTheory Filter Set Topology
noncomputable section
namespace Spectral

def realScore (A : ℝ → ℝ) := ∫ t, (auto A t)^2

def Best (F : ℝ → ℂ) :=
  ∀ B : ℝ → ℂ, Allowed B → objective B ≤ objective F * (energy B)^2

lemma compete {F : ℝ → ℂ} (best : Best F) (B : ℝ → ℝ)
    (hm : Measurable B) (hi : Integrable B) (hl : MemLp B 2)
    (he : ∀ x, B (-x) = B x) (hg : ∀ x, |x| < 1 → B x = 0)
    (hw : Integrable (fun x => x^2 * (B x)^2)) :
    realScore B ≤ objective F * (∫ x, x^2 * (B x)^2)^2 := by
  let G : ℝ → ℂ := fun x => ↑(B x)
  have hG : Allowed G := by
    refine ⟨by unfold G; fun_prop, ?_, ?_, ?_, ?_, ?_⟩
    · exact hi.ofReal
    · exact hl.ofReal
    · intro x
      simp [G, he]
    · intro x hx
      simp [G, hg x hx]
    · simpa only [G,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hw
  have h₁ : energy G = ∫ x, x^2 * (B x)^2 := by
    simp only [energy,G,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have h₂ : objective G = realScore B := by
    simp only [objective,G,← Complex.ofReal_mul,integral_complex_ofReal,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,realScore,auto]
  rw [← h₁, ← h₂]
  exact best _ hG

lemma major {F : ℝ → ℂ} (hf : Allowed F) (hn : energy F = 1) (best : Best F) :
    objective F = realScore (fun x => ‖F x‖) ∧
    ∀ t, ‖ac F t‖ = ac (fun x => ‖F x‖) t := by
  let A := fun x => ‖F x‖
  have he : ∀ x, A (-x) = A x := by intro x; simp [A,hf.herm]
  have hg : ∀ x, |x| < 1 → A x = 0 := by intro x hx; simp [A,hf.gap x hx]
  have eq : ∀ t, ac A t = auto A t := fun t => ac_convolution A he t
  have ub := compete best A hf.m.norm hf.i.norm hf.l.norm he hg hf.w
  change realScore A ≤ objective F * (energy F)^2 at ub
  rw [hn, one_pow, mul_one] at ub
  have cmp : ∀ t, ‖ac F t‖ ≤ auto A t := by
    intro t
    rw [← eq t]
    simpa only [ac, norm_mul, norm_star, star_trivial, A] using
      norm_integral_le_integral_norm (μ := volume) (fun x => star (F x) * F (x+t))
  have le : (fun t => ‖ac F t‖^2) ≤ (fun t => (auto A t)^2) :=
    fun t => pow_le_pow_left₀ (norm_nonneg _) (cmp t) 2
  have hc := (ac_regular F hf.l).1.norm.pow 2
  have ha := (auto_reg A hf.l.norm he).1.pow 2
  have hi := auto_sq A hf.i.norm hf.l.norm he
  have hi' : Integrable fun t => ‖ac F t‖^2 := by
    apply hi.mono' hc.aestronglyMeasurable
    filter_upwards with t
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact le t
  have idF : objective F = ∫ t, ‖ac F t‖^2 := by
    simp only [objective,ac_convolution F hf.herm]
  rw [idF] at ub ⊢
  have h := le_antisymm (integral_mono hi' hi le) ub
  refine ⟨h, fun t => ?_⟩
  have point := congrFun ((hc.ae_eq_iff_eq volume ha).mp
    ((integral_eq_iff_of_ae_le hi' hi (Eventually.of_forall le)).mp h)) t
  rw [eq t]
  exact (sq_eq_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (cmp t))).mp point
end Spectral
end
end Modulus

section Normalize
open MeasureTheory Filter

namespace Spectral

/-- Vanishing weighted energy forces the spectrum to vanish almost everywhere.
The gap supplies the value at the only zero of the weight. -/
private lemma zero_energy_objective (B : ℝ → ℂ) (hB : Allowed B) (h0 : energy B = 0) :
    objective B = 0 := by
  have hz : (fun x => x ^ 2 * ‖B x‖ ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hB.w).mp h0
  have hzero : B =ᵐ[volume] 0 := by
    filter_upwards [hz] with x hx
    change x ^ 2 * ‖B x‖ ^ 2 = 0 at hx
    change B x = 0
    rcases mul_eq_zero.mp hx with h | h
    · have hx0 : x = 0 := sq_eq_zero_iff.mp h
      exact hB.gap x (by simp [hx0])
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
  have hconv (t : ℝ) : (∫ x, B x * B (t - x)) = 0 := by
    have hzero' : (fun x => B x * B (t - x)) =ᵐ[volume] (fun _ => (0 : ℂ)) := by
      filter_upwards [hzero] with x hx
      simp [hx]
    rw [integral_congr_ae hzero', integral_zero]
  simp [objective, hconv]

private lemma rescale_spectrum (B : ℝ → ℂ) (hB : Allowed B) (r : ℝ) :
    let D := fun x => (r : ℂ) * B x
    Allowed D ∧ energy D = r ^ 2 * energy B ∧
      objective D = (r ^ 2) ^ 2 * objective B := by
  let D := fun x => (r : ℂ) * B x
  have hw (x : ℝ) : x ^ 2 * ‖D x‖ ^ 2 = r ^ 2 * (x ^ 2 * ‖B x‖ ^ 2) := by
    simp only [D, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hD : Allowed D := by
    refine ⟨measurable_const.mul hB.m, hB.i.const_mul _, hB.l.const_mul _, ?_, ?_, ?_⟩
    · intro x
      simp [D, hB.herm, star_mul, mul_comm]
    · intro x hx
      simp [D, hB.gap x hx]
    · simp_rw [hw]
      exact hB.w.const_mul _
  refine ⟨hD, ?_, ?_⟩
  · change energy D = _
    unfold energy
    simp_rw [hw]
    exact integral_const_mul _ _
  · have hprod (t x : ℝ) :
        D x * D (t - x) = (r : ℂ) ^ 2 * (B x * B (t - x)) := by
      unfold D
      ring
    have hconv (t : ℝ) : ‖∫ x, D x * D (t - x)‖ ^ 2 =
        (r ^ 2) ^ 2 * ‖∫ x, B x * B (t - x)‖ ^ 2 := by
      simp_rw [hprod t]
      rw [integral_const_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, mul_pow]
    change objective D = _
    unfold objective
    simp_rw [hconv]
    exact integral_const_mul _ _

/-- Normalize a nonzero competitor by its weighted L² norm. -/
theorem to_homogeneous (F : ℝ → ℂ)
    (hmax : ∀ B : ℝ → ℂ, Allowed B → energy B = 1 → objective B ≤ objective F) :
    ∀ B : ℝ → ℂ, Allowed B → objective B ≤ objective F * (energy B)^2 := by
  intro B hB
  have he : 0 ≤ energy B := integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rcases he.eq_or_lt with hz | hp
  · simp [zero_energy_objective B hB hz.symm, ← hz]
  let r := (Real.sqrt (energy B))⁻¹
  have hr : r ^ 2 = (energy B)⁻¹ := by
    dsimp only [r]
    rw [inv_pow, Real.sq_sqrt hp.le]
  obtain ⟨hD, hE, hO⟩ := rescale_spectrum B hB r
  rw [hr, inv_mul_cancel₀ hp.ne'] at hE
  have h := hmax _ hD hE
  rw [hO, hr, inv_pow, mul_comm, ← div_eq_mul_inv] at h
  exact (div_le_iff₀ (pow_pos hp 2)).mp h

end Spectral
end Normalize

section Euler
/-!
The tangent bound 2⟨A*A, B*B⟩ ≤ J(A) + J(B) is exact at B = A.
It gives stationarity without differentiating a parameter-dependent integral.
Testing the resulting identity against bounded truncations of its residual
then identifies the Euler equation almost everywhere on the two open rays.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace PhaseEuler

local instance : Measure.IsNegInvariant (volume : Measure ℝ) := by
  constructor
  change Measure.map (fun x : ℝ => -x) volume = volume
  simp

def cv (f g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ z, f z * g (x-z)

def wt (f : ℝ → ℝ) (x : ℝ) : ℝ := x * f x

def pert (f g : ℝ → ℝ) (t : ℝ) (x : ℝ) : ℝ := f x + t * g x

def en (f : ℝ → ℝ) : ℝ := ∫ x, x^2 * (f x)^2

def J (f : ℝ → ℝ) : ℝ := ∫ x, (cv f f x)^2

structure Good (f : ℝ → ℝ) : Prop where
  m : Measurable f
  i : Integrable f
  l : MemLp f 2
  e : ∀ x, f (-x) = f x
  g : ∀ x, |x| < 1 → f x = 0
  w : MemLp (wt f) 2

variable {f g : ℝ → ℝ}

lemma Good.ew (h : Good f) : Integrable (fun x => x^2 * (f x)^2) := by
  simpa only [wt, mul_pow] using h.w.integrable_sq

lemma Good.pert (hf : Good f) (hg : Good g) (t : ℝ) : Good (pert f g t) := by
  refine ⟨hf.m.add (hg.m.const_mul t), hf.i.add (hg.i.const_mul t),
    hf.l.add (hg.l.const_mul t), ?_, ?_, ?_⟩
  · intro x
    simp only [PhaseEuler.pert, hf.e, hg.e]
  · intro x hx
    simp [PhaseEuler.pert, hf.g x hx, hg.g x hx]
  · have he : wt (PhaseEuler.pert f g t) = PhaseEuler.pert (wt f) (wt g) t := by
      funext x
      unfold wt PhaseEuler.pert
      ring
    rw [he]
    exact hf.w.add (hg.w.const_mul t)

lemma prod_i (hf : Good f) (hg : Good g) (x : ℝ) :
    Integrable (fun z => f z * g (x-z)) :=
  hf.l.integrable_mul (hg.l.comp_measurePreserving (Measure.measurePreserving_sub_left volume x))

lemma cv_i (hf : Good f) (hg : Good g) : Integrable (cv f g) :=
  hf.i.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hg.i

lemma cv_bd (hf : Good f) (x : ℝ) :
    ‖cv f f x‖ ≤ (∫ z, (f z)^2) + (∫ z, (f z)^2) := by
  have hs : Integrable (fun z => (f (x-z))^2) :=
    (hf.l.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)).integrable_sq
  unfold cv
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := integral_mono (prod_i hf hf x).norm (hf.l.integrable_sq.add'' hs)
    (show (fun z => ‖f z * f (x-z)‖) ≤ (fun z => (f z)^2 + (f (x-z))^2) by
      intro z
      dsimp only
      rw [Real.norm_eq_abs]
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg (f z + f (x-z)), sq_nonneg (f z - f (x-z)),
        sq_nonneg (f z), sq_nonneg (f (x-z))])
  refine hi.trans_eq ?_
  rw [integral_add hf.l.integrable_sq hs, integral_sub_left_eq_self (fun z => (f z)^2) volume x]

lemma J_i (hf : Good f) : Integrable (fun x => (cv f f x)^2) := by
  simp only [sq]
  exact (cv_i hf hf).mul_bdd (cv_i hf hf).aestronglyMeasurable
    (Eventually.of_forall (cv_bd hf))

lemma cv_comm (f g : ℝ → ℝ) (x : ℝ) : cv f g x = cv g f x := by
  unfold cv
  rw [← integral_sub_left_eq_self (fun z => g z * f (x-z)) volume x]
  simp only [sub_sub_cancel, mul_comm]

lemma cv_pert (hf : Good f) (hg : Good g) (t x : ℝ) :
    cv (pert f g t) (pert f g t) x =
       cv f f x + (2*t) * cv g f x + t^2 * cv g g x := by
  have h : cv (pert f g t) (pert f g t) x =
      cv f f x + t * cv g f x + (t * cv f g x + t^2 * cv g g x) := by
    unfold cv
    simp only [← integral_const_mul]
    rw [← integral_add (prod_i hf hf x) ((prod_i hg hf x).const_mul t),
        ← integral_add ((prod_i hf hg x).const_mul t) ((prod_i hg hg x).const_mul (t^2)),
        ← integral_add ((prod_i hf hf x).add'' ((prod_i hg hf x).const_mul t))
          (((prod_i hf hg x).const_mul t).add'' ((prod_i hg hg x).const_mul (t^2)))]
    apply integral_congr_ae
    filter_upwards with z
    unfold pert
    ring
  rw [h, cv_comm f g]
  ring

lemma wt_mul_i (hf : Good f) (hg : Good g) :
    Integrable (fun x => wt f x * wt g x) := hf.w.integrable_mul hg.w

lemma en_pert (hf : Good f) (hg : Good g) (t : ℝ) :
    en (pert f g t) = en f + (2*t) * (∫ x, wt f x * wt g x) + t^2 * en g := by
  unfold en
  simp only [← integral_const_mul]
  have h := (wt_mul_i hf hg).const_mul (2*t)
  rw [← integral_add hf.ew h, ← integral_add (hf.ew.add'' h) (hg.ew.const_mul (t^2))]
  apply integral_congr_ae
  filter_upwards with x
  unfold wt pert
  ring

variable {h : ℝ → ℝ}

def pair (f g h : ℝ → ℝ) : ℝ := ∫ x, cv g h x * cv f f x

lemma pair_i (hf : Good f) (hg : Good g) (hh : Good h) :
    Integrable (fun x => cv g h x * cv f f x) :=
  (cv_i hg hh).mul_bdd (cv_i hf hf).aestronglyMeasurable
    (Eventually.of_forall (cv_bd hf))

lemma pair_bound (hf : Good f) (hg : Good g) : 2 * pair f g g ≤ J f + J g := by
  unfold pair J
  rw [← integral_const_mul, ← integral_add (J_i hf) (J_i hg)]
  apply integral_mono ((pair_i hf hg hg).const_mul 2) ((J_i hf).add'' (J_i hg))
  intro x
  change 2 * (cv g g x * cv f f x) ≤ (cv f f x)^2 + (cv g g x)^2
  nlinarith [sq_nonneg (cv f f x - cv g g x)]

lemma pair_pert (hf : Good f) (hg : Good g) (t : ℝ) :
    pair f (pert f g t) (pert f g t) =
       J f + (2*t) * pair f g f + t^2 * pair f g g := by
  unfold pair J
  simp only [← integral_const_mul]
  have h := (pair_i hf hg hf).const_mul (2*t)
  rw [← integral_add (J_i hf) h,
      ← integral_add ((J_i hf).add'' h) ((pair_i hf hg hg).const_mul (t^2))]
  apply integral_congr_ae
  filter_upwards with x
  rw [cv_pert hf hg]
  ring

lemma stationary (S p q r s : ℝ)
    (h : ∀ t : ℝ, 2 * (S + (2*t) * p + t^2 * q) ≤
      S + S * (1 + (2*t)*r + t^2 * s)^2) : p = S * r := by
  let F := fun t : ℝ => 4 * (S * r - p) + t * (S * ((2*r + t*s)^2 + 2*s) - 2*q)
  have hc : Continuous F := by unfold F; fun_prop
  have hF : ∀ t, 0 ≤ t * F t := by
    intro t
    unfold F
    convert sub_nonneg.mpr (h t) using 1
    ring
  have hp : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hn : Tendsto F (𝓝[<] 0) (𝓝 (F 0)) := (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hz : F 0 = 0 := by
    apply le_antisymm
    · apply le_of_tendsto hn
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t < 0 := ht
      exact le_of_not_gt (fun h' => (hF t).not_gt (mul_neg_of_neg_of_pos ht' h'))
    · apply ge_of_tendsto hp
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      exact le_of_not_gt (fun h' => (hF t).not_gt (mul_neg_of_pos_of_neg ht' h'))
  simp only [F, zero_mul, add_zero] at hz
  linarith

lemma pair_eq (hf : Good f) (hg : Good g) (hn : en f = 1)
    (hmax : ∀ b, Good b → J b ≤ J f * en b ^ 2) :
    pair f g f = J f * (∫ x, wt f x * wt g x) := by
  apply stationary _ _ (pair f g g) _ (en g)
  intro t
  have ht := hf.pert hg t
  have h := (pair_bound hf ht).trans (add_le_add le_rfl (hmax _ ht))
  rwa [pair_pert hf hg, en_pert hf hg, hn] at h

lemma pair_swap (hf : Good f) (hg : Good g) (hc : Continuous (cv f f)) :
    pair f g f = ∫ x, g x * cv f (cv f f) x := by
  have hi : Integrable (fun p : ℝ × ℝ => g p.2 * f (p.1 - p.2)) (volume.prod volume) :=
    hg.i.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hf.i
  have h := hi.mul_bdd (hc.comp continuous_fst).aestronglyMeasurable
    (Eventually.of_forall (fun p => cv_bd hf p.1))
  calc
    pair f g f = ∫ x, ∫ y, g y * f (x-y) * cv f f x := by
      unfold pair
      simp only [integral_mul_const, cv]
    _ = ∫ y, ∫ x, g y * f (x-y) * cv f f x := integral_integral_swap h
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [← integral_sub_left_eq_self (fun x => g y * f (x-y) * cv f f x) volume y]
      change _ = g y * ∫ x, f x * cv f f (y-x)
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [show y-x-y = -x by ring, hf.e, mul_assoc]


lemma cv_even (hf : ∀ x, f (-x) = f x) (hg : ∀ x, g (-x) = g x)
    (x : ℝ) : cv f g (-x) = cv f g x := by
  unfold cv
  rw [← integral_neg_eq_self (fun z => f z * g (-x-z)) volume]
  apply integral_congr_ae
  filter_upwards with z
  rw [hf, show -x - -z = -(x-z) by ring, hg]

lemma triple_cont (hf : Good f) (hc : Continuous (cv f f)) :
    Continuous (cv f (cv f f)) := by
  have hb : BddAbove (range (fun x => ‖cv f f x‖)) := by
    refine ⟨(∫ z, (f z)^2) + (∫ z, (f z)^2), ?_⟩
    rintro _ ⟨x, rfl⟩
    exact cv_bd hf x
  exact hb.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℝ ℝ) hf.i hc

def residual (f : ℝ → ℝ) (x : ℝ) : ℝ := cv f (cv f f) x - J f * x^2 * f x

lemma res_zero (hf : Good f) (hg : Good g) (hc : Continuous (cv f f))
    (hn : en f = 1) (hmax : ∀ b, Good b → J b ≤ J f * en b ^ 2) :
    (∫ x, g x * residual f x) = 0 := by
  have ht : Integrable (fun x => g x * cv f (cv f f) x) := by
    have hb : ∀ x, ‖cv f (cv f f) x‖ ≤ (∫ y, ‖f y‖) *
        ((∫ z, (f z)^2) + (∫ z, (f z)^2)) := by
      intro x
      change ‖∫ y, f y * cv f f (x-y)‖ ≤ _
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_mul_const]
      apply integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _))
        (hf.i.norm.mul_const _)
      filter_upwards with y
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (cv_bd hf _) (norm_nonneg _)
    exact hg.i.mul_bdd (triple_cont hf hc).aestronglyMeasurable (Eventually.of_forall hb)
  have hr : (fun x => g x * residual f x) =
      (fun x => g x * cv f (cv f f) x - J f * (wt f x * wt g x)) := by
    funext x
    unfold residual wt
    ring
  rw [hr, integral_sub ht ((wt_mul_i hf hg).const_mul (J f)),
      integral_const_mul, ← pair_swap hf hg hc, pair_eq hf hg hn hmax, sub_self]

def cut (r : ℝ → ℝ) (n : ℕ) : Set ℝ :=
  {x | 1 < |x| ∧ |x| ≤ (n : ℝ) ∧ |r x| ≤ (n : ℝ)}

lemma good_cut {r : ℝ → ℝ} (hm : Measurable r) (he : ∀ x, r (-x) = r x)
    (n : ℕ) : Good ((cut r n).indicator r) := by
  have hs : MeasurableSet (cut r n) :=
    (measurableSet_lt measurable_const (continuous_abs.measurable)).inter
      ((measurableSet_le (continuous_abs.measurable) measurable_const).inter
        (measurableSet_le (continuous_abs.measurable.comp hm) measurable_const))
  have hf : volume (cut r n) ≠ ∞ := by
    have sub : cut r n ⊆ Icc (-(n : ℝ)) (n : ℝ) := fun _ hx => abs_le.mp hx.2.1
    exact (lt_of_le_of_lt (measure_mono sub) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  have h₀ := hm.indicator hs
  have h₁ : ∀ p : ℝ≥0∞, MemLp ((cut r n).indicator r) p := by
    intro p
    apply (memLp_indicator_const p hs (n : ℝ) (Or.inr hf)).mono' h₀.aestronglyMeasurable
    filter_upwards with x
    by_cases hx : x ∈ cut r n
    · rw [indicator_of_mem hx, indicator_of_mem hx, Real.norm_eq_abs]
      exact hx.2.2
    · simp [hx]
  refine ⟨h₀, memLp_one_iff_integrable.mp (h₁ 1), h₁ 2, ?_, ?_, ?_⟩
  · intro x
    simp [indicator, cut, he]
  · intro x hx
    exact indicator_of_notMem (fun h => (not_lt_of_ge hx.le) h.1) _
  · apply (memLp_indicator_const 2 hs ((n:ℝ)*(n:ℝ)) (Or.inr hf)).mono'
      (measurable_id.mul h₀).aestronglyMeasurable
    filter_upwards with x
    change ‖x * (cut r n).indicator r x‖ ≤ _
    by_cases hx : x ∈ cut r n
    · rw [indicator_of_mem hx, indicator_of_mem hx, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hx.2.1 hx.2.2 (abs_nonneg _) (by positivity)
    · simp [hx]

lemma fundamental {r : ℝ → ℝ} (hm : Measurable r) (he : ∀ x, r (-x) = r x)
    (h : ∀ g, Good g → (∫ x, g x * r x) = 0) :
    ∀ᵐ x, 1 < |x| → r x = 0 := by
  have ha : ∀ᵐ x : ℝ, ∀ n : ℕ, ((cut r n).indicator r x)^2 = 0 := by
    rw [ae_all_iff]
    intro n
    have hg := good_cut hm he n
    have hi := h _ hg
    have hi' : (∫ x, ((cut r n).indicator r x)^2) = 0 := by
      refine Eq.trans (integral_congr_ae ?_) hi
      filter_upwards with x
      by_cases hx : x ∈ cut r n <;> simp [hx, sq]
    exact (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hg.l.integrable_sq).mp hi'
  filter_upwards [ha] with x hx h₁
  obtain ⟨n, hn⟩ := exists_nat_gt (max |x| |r x|)
  have hm' : x ∈ cut r n :=
    ⟨h₁, (le_max_left _ _).trans hn.le, (le_max_right _ _).trans hn.le⟩
  have hz := hx n
  rw [indicator_of_mem hm'] at hz
  exact sq_eq_zero_iff.mp hz


/-- Euler equation for an even real maximizer of the squared convolution norm.
The comparison class includes signed perturbations.  The supplied boundedness
of the self-convolution is redundant, since `cv_bd` proves it directly. -/
theorem equation (A : ℝ → ℝ) (hm : Measurable A)
    (hi : Integrable A) (h2 : MemLp A 2) (he : ∀ x, A (-x) = A x)
    (hg : ∀ x, |x| < 1 → A x = 0)
    (hn : (∫ x, x^2 * (A x)^2) = 1)
    (hc : Continuous (fun ξ => ∫ z, A z * A (ξ-z)))
    (_hb : ∃ C : ℝ, ∀ ξ, |∫ z, A z * A (ξ-z)| ≤ C)
    (hp : 0 < (∫ ξ, (∫ z, A z * A (ξ-z))^2))
    (hmax : ∀ B : ℝ → ℝ, Measurable B → Integrable B → MemLp B 2 →
      (∀ x, B (-x) = B x) → (∀ x, |x| < 1 → B x = 0) →
      Integrable (fun x => x^2 * (B x)^2) →
      (∫ ξ, (∫ z, B z * B (ξ-z))^2) ≤
        (∫ ξ, (∫ z, A z * A (ξ-z))^2) * (∫ x, x^2 * (B x)^2)^2) :
    ∀ᵐ x : ℝ, 1 < |x| → A x =
      (∫ y, A y * (∫ z, A z * A ((x-y)-z))) /
        ((∫ ξ, (∫ z, A z * A (ξ-z))^2) * x^2) := by
  have hw : MemLp (wt A) 2 := by
    apply (memLp_two_iff_integrable_sq (measurable_id.mul hm).aestronglyMeasurable).mpr
    change Integrable (fun x => (x * A x)^2)
    simp only [mul_pow]
    exact Integrable.of_integral_ne_zero (by rw [hn]; exact one_ne_zero)
  have ha : Good A := ⟨hm, hi, h2, he, hg, hw⟩
  have hm' : Measurable (residual A) :=
    (triple_cont ha hc).measurable.sub ((measurable_const.mul
      (measurable_id.pow_const 2)).mul hm)
  have he' : ∀ x, residual A (-x) = residual A x := by
    intro x
    simp only [residual, cv_even he (cv_even he he), neg_sq, he]
  have hz := fundamental hm' he' (fun _ hg' =>
    res_zero ha hg' hc hn (fun B hB => hmax B hB.m hB.i hB.l hB.e hB.g hB.ew))
  filter_upwards [hz] with x hx hx'
  have hx₀ : x ≠ 0 := abs_pos.mp ((show (0:ℝ) < 1 by norm_num).trans hx')
  have hj : 0 < J A := hp
  change A x = cv A (cv A A) x / (J A * x^2)
  apply (eq_div_iff (by positivity : J A * x^2 ≠ 0)).mpr
  rw [mul_comm]
  exact (sub_eq_zero.mp (hx hx')).symm

end PhaseEuler
end
end Euler

section Propagate
open MeasureTheory Filter Set Topology
noncomputable section
namespace Spectral

lemma away_boundary : ∀ᵐ x : ℝ, |x| < 1 ∨ 1 < |x| := by
  filter_upwards [volume.ae_ne (1 : ℝ), volume.ae_ne (-1 : ℝ)] with x h₁ h₂
  exact lt_or_gt_of_ne (fun h => ((abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h).elim h₁ h₂)

lemma positive_rays {K V : ℝ → ℝ} (hc : Continuous K) (h₀ : 0 < K 0)
    (step : ∀ x y, 1 < |x| → 1 < |y| → 0 < V x → 0 < K (y-x) → 0 < V y)
    (seed : ∃ x, 1 < |x| ∧ 0 < V x ∧ 0 < V (-x)) :
    ∀ x, 1 < |x| → 0 < V x := by
  have ray : ∀ s : Set ℝ, IsPreconnected s → (∀ x ∈ s, 1 < |x|) →
      ∀ x ∈ s, ∀ y ∈ s, 0 < V x → 0 < V y := by
    intro s hs he x hx y hy
    refine (hs.induction₂ (fun a b => 0 < V a ↔ 0 < V b) ?_
      (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hx hy).mp
    intro a ha
    have h₁ : ∀ᶠ b in 𝓝 a, 0 < K (b-a) :=
      (hc.comp (continuous_id.sub continuous_const)).continuousAt.eventually
        (Ioi_mem_nhds (by simpa using h₀))
    have h₂ : ∀ᶠ b in 𝓝 a, 0 < K (a-b) :=
      (hc.comp (continuous_const.sub continuous_id)).continuousAt.eventually
        (Ioi_mem_nhds (by simpa using h₀))
    filter_upwards [h₁.filter_mono nhdsWithin_le_nhds,
      h₂.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with b ab ba hb
    exact ⟨fun h => step a b (he a ha) (he b hb) h ab,
      fun h => step b a (he b hb) (he a ha) h ba⟩
  have right := ray (Ioi 1) isPreconnected_Ioi (fun x hx => lt_of_lt_of_le hx (le_abs_self x))
  have left := ray (Iio (-1)) isPreconnected_Iio (fun x hx =>
    lt_of_lt_of_le (by change x < -1 at hx; linarith : (1:ℝ) < -x) (neg_le_abs x))
  obtain ⟨x,hx,p,q⟩ := seed
  intro y hy
  rcases lt_abs.mp hx with a | a <;> rcases lt_abs.mp hy with b | b
  · exact right x a y b p
  · exact left (-x) (neg_lt_neg a) y (by linarith : y < -1) q
  · exact right (-x) a y b q
  · exact left x (by linarith : x < -1) y (by linarith : y < -1) p

/-- The Euler representative is continuous and strictly positive on both open rays.
The two seeds are reflections of one another; the propagation itself is local. -/
lemma propagate (A : ℝ → ℝ) (hi : Integrable A) (h : MemLp A 2)
    (he : ∀ x, A (-x) = A x) (hg : ∀ x, |x| < 1 → A x = 0)
    (ha : ∀ x, 0 ≤ A x) (hn : ∫ x, x^2*(A x)^2 = 1)
    (S : ℝ) (hs : 0 < S)
    (eq : ∀ᵐ x : ℝ, 1 < |x| → A x = (∫ y, A y * auto A (x-y)) / (S*x^2)) :
    ∃ V : ℝ → ℝ, ContinuousOn V {x | 1 < |x|} ∧
      (∀ x, 1 < |x| → 0 < V x) ∧ ∀ᵐ x : ℝ, 1 < |x| → A x = V x := by
  obtain ⟨hc,C,hC⟩ := auto_reg A h he
  let E := {x : ℝ | 1 < |x|}
  have ho : IsOpen E := isOpen_lt continuous_const continuous_abs
  let H := fun x => ∫ y, A y * auto A (x-y)
  let V := fun x => H x / (S*x^2)
  have hC' : ∀ x, ‖auto A x‖ ≤ C := by simpa only [Real.norm_eq_abs] using hC
  have hb : BddAbove (range fun x => ‖auto A x‖) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hC' x
  have hcH : Continuous H :=
    hb.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℝ ℝ) hi hc
  have hd : ∀ x ∈ E, 0 < S*x^2 := by
    intro x hx
    have hx' : x ≠ 0 := abs_pos.mp (lt_trans zero_lt_one hx)
    exact mul_pos hs (sq_pos_of_ne_zero hx')
  have hcV : ContinuousOn V E :=
    hcH.continuousOn.div (continuous_const.mul (continuous_id.pow 2)).continuousOn
      (fun x hx => (hd x hx).ne')
  change ∀ᵐ x : ℝ, x ∈ E → A x = V x at eq
  refine ⟨V, hcV, ?_, eq⟩
  apply positive_rays hc (auto_pos A h he hn)
  · intro x y hx hy px pxy
    apply div_pos _ (hd y hy)
    have hn' : 0 ≤ (fun z => A z * auto A (y-z)) :=
      fun z => mul_nonneg (ha z) (integral_nonneg (fun w => mul_nonneg (ha w) (ha _)))
    have hi' : Integrable (fun z => A z * auto A (y-z)) :=
      hi.mul_bdd (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (Eventually.of_forall (fun z => hC' (y-z)))
    refine lt_of_le_of_ne (integral_nonneg hn') ?_
    intro hz
    have hzero := (integral_eq_zero_iff_of_nonneg hn' hi').mp hz.symm
    have hz' : (fun z => V z * auto A (y-z)) =ᵐ[volume.restrict E] (fun _ => 0) := by
      apply (ae_restrict_iff' ho.measurableSet).mpr
      filter_upwards [eq, hzero] with z h₁ h₂ hext
      rw [← h₁ hext]
      exact h₂
    have hpt := Measure.eqOn_open_of_ae_eq hz' ho
      (hcV.mul (hc.comp (continuous_const.sub continuous_id)).continuousOn)
      continuousOn_const
    exact (mul_pos px pxy).ne' (hpt hx)
  · by_contra hseed
    apply not_zero A hn
    have eq' := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae eq
    filter_upwards [away_boundary, eq, eq'] with x hx hex hneg
    rcases hx with hx | hx
    · exact hg x hx
    · by_contra hpos
      have hp : 0 < A x := lt_of_le_of_ne (ha x) (Ne.symm hpos)
      have hx' : -x ∈ E := by simpa [E] using hx
      apply hseed
      exact ⟨x, hx, (hex hx) ▸ hp, by rw [← hneg hx', he]; exact hp⟩

end Spectral
end
end Propagate

section Character
open MeasureTheory Filter Set Topology

/-! Character rigidity on the union of the two exterior rays. -/

private lemma exterior_exp_of_character (c : ℝ → ℂ) (hc : Continuous c)
    (hn : ∀ t, ‖c t‖ = 1) (hz : c 0 = 1)
    (hm : ∀ s t, c (s + t) = c s * c t) :
    ∃ a : ℝ, ∀ x : ℝ, c x = Complex.exp (↑a * ↑x * Complex.I) := by
  let f : C(ℝ, Circle) := ⟨fun t => ⟨c t, mem_sphere_zero_iff_norm.mpr (hn t)⟩,
    hc.subtype_mk _⟩
  have f0 : Circle.exp 0 = f 0 := by
    apply Subtype.ext
    change ↑(Circle.exp 0) = c 0
    simp [hz]
  obtain ⟨g, ⟨hg0, hg⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 0 f0
  have he (x : ℝ) : Circle.exp (g x) = f x := congrFun hg x
  have ha (s t : ℝ) : g (s + t) = g s + g t := by
    suffices (fun r => g (r + t)) = fun r => g r + g t from congrFun this s
    refine Circle.isCoveringMap_exp.eq_of_comp_eq
      (g.continuous.comp (continuous_id.add continuous_const))
      (g.continuous.add continuous_const) ?_ 0 ?_
    · funext r
      change Circle.exp (g (r + t)) = Circle.exp (g r + g t)
      rw [Circle.exp_add, he, he, he]
      apply Subtype.ext
      exact hm r t
    · simp [hg0]
  let G : ℝ →+ ℝ := { toFun := g, map_zero' := hg0, map_add' := ha }
  refine ⟨g 1, fun x => ?_⟩
  have hlin : g x = g 1 * x := by
    have hlin' := map_real_smul G g.continuous x 1
    rw [smul_eq_mul, smul_eq_mul, mul_one, mul_comm x] at hlin'
    exact hlin'
  have hx : (↑(Circle.exp (g x)) : ℂ) = c x := congrArg Subtype.val (he x)
  rw [← hx, Circle.coe_exp, hlin, Complex.ofReal_mul]

/-- Near zero the change in phase is bounded by the L¹ translation error
of the restriction to (1,4), by testing on the unit interval (2,3). -/
private lemma exterior_continuous (u c : ℝ → ℂ) (hm : Measurable u)
    (hu : ∀ᵐ x : ℝ, 1 < |x| → ‖u x‖ = 1)
    (h : ∀ t : ℝ, ∀ᵐ x : ℝ, 1 < |x| → 1 < |x+t| → u (x+t) = c t * u x)
    (hz : c 0 = 1) (hmul : ∀ s t, c (s+t) = c s * c t) :
    Continuous c := by
  have hi : IntegrableOn u (Ioo 1 4) := by
    have hb : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 1 4) :=
      integrableOn_const (by simp [Real.volume_Ioo])
    refine Integrable.mono' hb hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hu] with x hx hux
    exact (hux (hx.1.trans_le (le_abs_self x))).le
  let v := (hi.integrable_indicator measurableSet_Ioo).toL1 ((Ioo 1 4).indicator u)
  have hv : ⇑v =ᵐ[volume] (Ioo 1 4).indicator u :=
    (hi.integrable_indicator measurableSet_Ioo).coeFn_toL1
  let S : ℝ → C(ℝ, ℝ) := fun t => ⟨(· + t), continuous_id.add continuous_const⟩
  have hS : Continuous S :=
    (ContinuousMap.mk (fun p : ℝ × ℝ => p.2 + p.1) (continuous_snd.add continuous_fst)).curry.continuous
  have mp (t : ℝ) : MeasurePreserving (S t) volume volume :=
    measurePreserving_add_right volume t
  let V (t : ℝ) := Lp.compMeasurePreserving (S t) (mp t) v
  have hV : Continuous V :=
    (continuous_const (y := v)).compMeasurePreservingLp hS mp (by simp)
  have hV0 : V 0 = v := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving v (mp 0)] with x hx
    change V 0 x = v (x + 0) at hx
    rw [add_zero] at hx
    exact hx
  have h0 : ContinuousAt c 0 := by
    rw [ContinuousAt, hz, tendsto_iff_norm_sub_tendsto_zero]
    have ht : Tendsto (fun t => ‖V t - v‖) (𝓝 0) (𝓝 0) := by
      simpa [hV0] using ((hV.sub (continuous_const (y := v))).norm.tendsto 0)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)]
      with t ht
    calc
      ‖c t - 1‖ = ∫ _ : ℝ in Ioo 2 3, ‖c t - 1‖ := by
        rw [setIntegral_const, measureReal_def, Real.volume_Ioo]
        norm_num
      _ = ∫ x : ℝ in Ioo 2 3, ‖(V t - v) x‖ := by
        apply setIntegral_congr_ae measurableSet_Ioo
        filter_upwards [h t, hu, hv, (mp t).quasiMeasurePreserving.ae hv,
          Lp.coeFn_sub (V t) v, Lp.coeFn_compMeasurePreserving v (mp t)]
          with x hx hux hvx hvxt hd he hxI
        have hx1 : x ∈ Ioo (1 : ℝ) 4 := ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
        have hx2 : x + t ∈ Ioo (1 : ℝ) 4 :=
          ⟨by linarith [hxI.1, ht.1], by linarith [hxI.2, ht.2]⟩
        have h1 := hx1.1.trans_le (le_abs_self x)
        have h2 := hx2.1.trans_le (le_abs_self (x + t))
        change V t x = v (x + t) at he
        change v (x + t) = _ at hvxt
        change (V t - v) x = V t x - v x at hd
        rw [hd, he, hvxt, hvx]
        change ‖c t - 1‖ = ‖(Ioo 1 4).indicator u (x+t) - (Ioo 1 4).indicator u x‖
        rw [indicator_of_mem hx2, indicator_of_mem hx1, hx h1 h2,
          ← sub_one_mul, norm_mul, hux h1, mul_one]
      _ ≤ ‖V t - v‖ := by
        rw [L1.norm_eq_integral_norm]
        exact setIntegral_le_integral (L1.integrable_coeFn _).norm
          (Eventually.of_forall fun _ => norm_nonneg _)
  rw [continuous_iff_continuousAt]
  intro x
  have hx : Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) := by
    simpa using (continuous_id.sub (continuous_const (y := x))).tendsto x
  have ht := (h0.tendsto.comp hx).mul_const (c x)
  simpa [Function.comp_def, ← hmul, hz] using ht

private lemma exterior_large {p : ℝ → Prop} (a : ℝ) (hp : ∀ᵐ x : ℝ, p x) :
    ∃ x, a < x ∧ p x :=
  Measure.exists_mem_of_measure_ne_zero_of_ae
    (show volume (Ioi a) ≠ 0 by simp [Real.volume_Ioi]) (ae_restrict_of_ae hp)

private lemma exterior_mul (u c : ℝ → ℂ)
    (hu : ∀ᵐ x : ℝ, 1 < |x| → ‖u x‖ = 1)
    (h : ∀ t : ℝ, ∀ᵐ x : ℝ, 1 < |x| → 1 < |x+t| → u (x+t) = c t * u x) :
    (∀ t, ‖c t‖ = 1) ∧ c 0 = 1 ∧ ∀ s t, c (s+t) = c s * c t := by
  have hn (t : ℝ) : ‖c t‖ = 1 := by
    obtain ⟨x, hx, hx1, hx2, he⟩ := exterior_large (max 1 (1-t))
      (hu.and (((measurePreserving_add_right volume t).quasiMeasurePreserving.ae hu).and (h t)))
    rcases max_lt_iff.mp hx with ⟨hl, hr⟩
    have h1 := hl.trans_le (le_abs_self x)
    have h2 := (show 1 < x + t by linarith).trans_le (le_abs_self (x+t))
    have hh := hx2 h2
    rw [he h1 h2, norm_mul, hx1 h1, mul_one] at hh
    exact hh
  have hmul (s t : ℝ) : c (s+t) = c s * c t := by
    obtain ⟨x, hx, hx1, hxt, hxs, hxts⟩ := exterior_large (max 1 (max (1-t) (1-(s+t))))
      (hu.and ((h t).and (((measurePreserving_add_right volume t).quasiMeasurePreserving.ae
        (h s)).and (h (s+t)))))
    simp only [max_lt_iff] at hx
    have h1 := hx.1.trans_le (le_abs_self x)
    have ht := (show 1 < x + t by linarith [hx.2.1]).trans_le (le_abs_self (x+t))
    have hst := (show 1 < x + (s+t) by linarith [hx.2.2]).trans_le (le_abs_self (x+(s+t)))
    have he : x+t+s = x+(s+t) := by abel
    have hnz : u x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx1 h1]; exact one_ne_zero)
    apply mul_right_cancel₀ hnz
    rw [← hxts h1 hst, mul_assoc, ← hxt h1 ht, ← he, hxs ht (he.symm ▸ hst)]
  refine ⟨hn, ?_, hmul⟩
  have hnz : c 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  apply mul_left_cancel₀ hnz
  rw [← hmul, add_zero, mul_one]

/-- Switch the two almost-everywhere quantifiers before choosing a base point.
The change of variables y ↦ y-x then reaches *both* components. -/
private lemma exterior_constant (u c : ℝ → ℂ) (hm : Measurable u)
    (hu : ∀ᵐ x : ℝ, 1 < |x| → ‖u x‖ = 1)
    (hs : ∀ᵐ x : ℝ, 1 < |x| → u (-x) = star (u x))
    (h : ∀ t : ℝ, ∀ᵐ x : ℝ, 1 < |x| → 1 < |x+t| → u (x+t) = c t * u x)
    (hc : Continuous c) (hn : ∀ t, ‖c t‖ = 1) (hz : c 0 = 1)
    (hmul : ∀ s t, c (s+t) = c s * c t) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᵐ x : ℝ, 1 < |x| → u x = (σ : ℂ) * c x := by
  let P (t x : ℝ) := 1 < |x| → 1 < |x+t| → u (x+t) = c t * u x
  have hP : MeasurableSet {z : ℝ × ℝ | P z.1 z.2} := by
    unfold P
    refine MeasurableSet.imp (measurableSet_lt measurable_const (continuous_snd.abs.measurable)) ?_
    have hm' := (measurable_snd (α := ℝ) (β := ℝ)).add measurable_fst
    exact MeasurableSet.imp (measurableSet_lt measurable_const ((continuous_snd.add continuous_fst).abs.measurable))
      (measurableSet_eq_fun (hm.comp hm') ((hc.measurable.comp measurable_fst).mul
        (hm.comp measurable_snd)))
  have ha : ∀ᵐ x : ℝ, ∀ᵐ t : ℝ, P t x := (Measure.ae_ae_comm (p := P) hP).mp (.of_forall h)
  obtain ⟨x, hx, hx1, hx2⟩ := exterior_large 1 (hu.and ha)
  have h1 := hx.trans_le (le_abs_self x)
  have hnz (t : ℝ) : c t ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  let z := u x / c x
  have hz1 : ‖z‖ = 1 := by simp [z, hx1 h1, hn]
  have hu' : ∀ᵐ y : ℝ, 1 < |y| → u y = z * c y := by
    filter_upwards [(measurePreserving_sub_right volume x).quasiMeasurePreserving.ae hx2]
      with y hy hy1
    have he : x + (y - x) = y := by abel
    have hxy := hy h1 (by rw [he]; exact hy1)
    rw [he] at hxy
    have hcxy : c y = c x * c (y - x) := (congrArg c he.symm).trans (hmul x (y-x))
    rw [hxy, hcxy, ← mul_assoc, show z * c x = u x from div_mul_cancel₀ _ (hnz x), mul_comm]
  have refl : MeasurePreserving (fun t : ℝ => -t) volume volume := by
    refine ⟨measurable_neg, ?_⟩
    simp
  have hreal : star z = z := by
    obtain ⟨t, ht, ht1, ht2, ht3⟩ := exterior_large 1
      (hs.and (hu'.and (refl.quasiMeasurePreserving.ae hu')))
    have ht0 := ht.trans_le (le_abs_self t)
    have hneg : star (c t) = c (-t) := by
      apply mul_left_cancel₀ (hnz t)
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn,
        ← hmul, add_neg_cancel, hz]
      simp
    have hsym := ht1 ht0
    rw [ht2 ht0, ht3 (by simpa using ht0), star_mul, hneg, mul_comm (c (-t))] at hsym
    exact mul_right_cancel₀ (hnz (-t)) hsym.symm
  obtain ⟨σ, hσ⟩ := Complex.conj_eq_iff_real.mp hreal
  rw [hσ, Complex.norm_real, Real.norm_eq_abs] at hz1
  exact ⟨σ, (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hz1, hσ ▸ hu'⟩

theorem exterior_character (u : ℝ → ℂ) (hm : Measurable u)
    (hu : ∀ᵐ x : ℝ, 1 < |x| → ‖u x‖ = 1)
    (hs : ∀ᵐ x : ℝ, 1 < |x| → u (-x) = star (u x))
    (h : ∀ t : ℝ, ∃ c : ℂ, ∀ᵐ x : ℝ, 1 < |x| → 1 < |x+t| → u (x+t) = c * u x) :
    ∃ a : ℝ, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ᵐ x : ℝ, 1 < |x| → u x = (σ : ℂ) * Complex.exp (↑a * ↑x * Complex.I) := by
  choose c hc using h
  obtain ⟨hn, hz, hmul⟩ := exterior_mul u c hu hc
  have hcont := exterior_continuous u c hm hu hc hz hmul
  obtain ⟨a, ha⟩ := exterior_exp_of_character c hcont hn hz hmul
  obtain ⟨σ, hσ, he⟩ := exterior_constant u c hm hu hs hc hcont hn hz hmul
  exact ⟨a, σ, hσ, by simpa only [ha] using he⟩
end Character

section Phase
open MeasureTheory Filter Set Topology
noncomputable section
namespace Spectral

/-- Phase rigidity of a maximizing real high-pass spectrum.
The optimization uses unit weighted L² energy, not assumed stationarity. -/
theorem rigidity (F : ℝ → ℂ) (hf : Allowed F) (hn : energy F = 1)
    (hmax : ∀ B : ℝ → ℂ, Allowed B → energy B = 1 → objective B ≤ objective F) :
    (∃ V : ℝ → ℝ, ContinuousOn V {x | 1 < |x|} ∧
      (∀ x, 1 < |x| → 0 < V x) ∧ ∀ᵐ x : ℝ, 1 < |x| → ‖F x‖ = V x) ∧
    ∃ a σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ᵐ x : ℝ, F x = (σ : ℂ) * Complex.exp (↑a * ↑x * Complex.I) * ↑‖F x‖ := by
  have best : Best F := to_homogeneous F hmax
  obtain ⟨same,eq⟩ := major hf hn best
  let A := fun x => ‖F x‖
  have he : ∀ x, A (-x) = A x := by intro x; simp [A,hf.herm]
  have hg : ∀ x, |x| < 1 → A x = 0 := by intro x hx; simp [A,hf.gap x hx]
  have hA := auto_reg A hf.l.norm he
  have hp := auto_energy A hf.i.norm hf.l.norm he hn
  have el := PhaseEuler.equation A hf.m.norm hf.i.norm hf.l.norm he hg hn
    hA.1 hA.2 hp (by
      intro B m i l e g w
      have q := compete best B m i l e g w
      rw [same] at q
      exact q)
  have repr := propagate A hf.i.norm hf.l.norm he hg (fun _ => norm_nonneg _) hn
    (realScore A) hp el
  refine ⟨repr, ?_⟩
  obtain ⟨V,_,pv,ev⟩ := repr
  have pos : ∀ᵐ x : ℝ, 1 < |x| → 0 < ‖F x‖ := by
    filter_upwards [ev] with x ex hx
    exact lt_of_lt_of_eq (pv x hx) (ex hx).symm
  have hm : Measurable (unitPart F) := by
    unfold unitPart
    exact hf.m.div (Complex.continuous_ofReal.measurable.comp hf.m.norm)
  have hu : ∀ᵐ x : ℝ, 1 < |x| → ‖unitPart F x‖ = 1 := by
    filter_upwards [pos] with x px hx
    rw [unitPart,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self (px hx).ne']
  have hs : ∀ᵐ x : ℝ, 1 < |x| → unitPart F (-x) = star (unitPart F x) := by
    filter_upwards with x _
    simp [unitPart,hf.herm]
  obtain ⟨a,σ,sg,eu⟩ := exterior_character _ hm hu hs (ac_shift F hf.l pos eq)
  refine ⟨a,σ,sg,?_⟩
  filter_upwards [eu,pos,away_boundary] with x ex px hx
  rcases hx with h|h
  · simp [hf.gap x h]
  exact (div_eq_iff (show (‖F x‖ : ℂ) ≠ 0 by exact_mod_cast (px h).ne')).mp (ex h)

end Spectral
end
end Phase

section Wave
open MeasureTheory Filter
open scoped FourierTransform RealInnerProductSpace ComplexConjugate

namespace Spectral

lemma wave_real (F : ℝ → ℂ) (hf : Allowed F) (x : ℝ) :
    ((𝓕⁻ F x).re : ℂ) = 𝓕⁻ F x := by
  apply Complex.conj_eq_iff_re.mp
  rw [Real.fourierInv_eq, ← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self (fun y => 𝐞 ⟪y, x⟫ • F y) volume]
  apply integral_congr_ae
  filter_upwards with y
  simp only [Circle.smul_def, smul_eq_mul, map_mul, Circle.starRingEnd_addChar,
    inner_neg_left, hf.herm, Complex.star_def]

/-- Modulation turns the integrand into the convolution of two twisted
spectra. This avoids any continuity requirement on the original spectrum. -/
lemma wave_sq (F : ℝ → ℂ) (hf : Allowed F) (x : ℝ) :
    𝓕⁻ (fun t => ∫ y, F y * F (t-y)) x = (𝓕⁻ F x)^2 := by
  let g (t : ℝ) := 𝐞 ⟪t, x⟫ • F t
  have hg : Integrable g := by
    simpa only [inner_neg_right, neg_neg] using
      (Real.fourierIntegral_convergent_iff (-x)).mpr hf.i
  rw [Real.fourierInv_eq, Real.fourierInv_eq, sq]
  have hi : (∫ t, ∫ y, g y * g (t-y)) = (∫ y, g y) * (∫ y, g y) :=
    integral_convolution (ContinuousLinearMap.mul ℂ ℂ) hg hg
  refine Eq.trans ?_ hi
  apply integral_congr_ae
  filter_upwards with t
  rw [Circle.smul_def, smul_eq_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have he : 𝐞 ⟪t, x⟫ = 𝐞 ⟪y, x⟫ * 𝐞 ⟪t-y, x⟫ := by
    rw [← AddChar.map_add_eq_mul, ← inner_add_left, add_sub_cancel]
  rw [he, Circle.coe_mul]
  simp only [g, Circle.smul_def, smul_eq_mul]
  ring

end Spectral
end Wave

section Weighted
open MeasureTheory Filter
namespace Spectral

/-- The spectral gap allows an integrable majorant with no singularity at zero. -/
lemma weighted_l1 (F : ℝ → ℂ) (hm : Measurable F) (hg : ∀ x, |x| < 1 → F x = 0)
    (hw : Integrable (fun x => x^2 * ‖F x‖^2)) : Integrable F := by
  refine (hw.add integrable_inv_one_add_sq).mono' hm.aestronglyMeasurable ?_
  filter_upwards with x
  change ‖F x‖ ≤ x^2 * ‖F x‖^2 + (1 + x^2)⁻¹
  by_cases hx : |x| < 1
  · rw [hg x hx, norm_zero]; positivity
  have h : 1 ≤ x^2 := by
    simpa only [one_pow, sq_abs] using pow_le_pow_left₀ zero_le_one (not_lt.mp hx) 2
  have hp : 0 < 1 + x^2 := by positivity
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add, mul_inv_cancel₀ hp.ne']
  nlinarith only [sq_nonneg ((1+x^2)*‖F x‖ - 1),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h) hp.le) (sq_nonneg ‖F x‖)]

end Spectral
end Weighted

section Plancherel
/-!
Compatibility of the ordinary inverse Fourier integral with the L² isometry.
We compare their actions on test functions, using Fubini for the integral
transform and the tempered-distribution embedding for the L² transform.
-/
open MeasureTheory Filter Real SchwartzMap
open scoped FourierTransform ComplexInnerProductSpace ContDiff
noncomputable section
namespace Spectral

lemma inv_dual (F : ℝ → ℂ) (hi : Integrable F) (g : 𝓢(ℝ, ℂ)) :
    (∫ x, g x • (𝓕⁻ F x)) = ∫ x, (𝓕⁻ g x) • F x := by
  rw [SchwartzMap.fourierInv_coe]
  have he : (-innerₗ ℝ).flip = -innerₗ ℝ := by
    ext
    simp
  have hc : Continuous (fun p : ℝ × ℝ => (-innerₗ ℝ) p.1 p.2) :=
    continuous_inner.neg
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := -innerₗ ℝ) continuous_fourierChar hc (g.integrable (μ := volume)) hi
  rw [he] at h
  exact h.symm

lemma inv_agree (F : ℝ → ℂ) (hi : Integrable F) (hl : MemLp F 2) :
    (𝓕⁻ F) =ᵐ[volume] ⇑(𝓕⁻ (hl.toLp F) : Lp ℂ 2 (volume : Measure ℝ)) := by
  have hc : Continuous (𝓕⁻ F) :=
    VectorFourier.fourierIntegral_continuous (L := -innerₗ ℝ)
      continuous_fourierChar continuous_inner.neg hi
  let f := hl.toLp F
  apply ae_eq_of_integral_contDiff_smul_eq hc.locallyIntegrable
    ((Lp.memLp (𝓕⁻ f)).locallyIntegrable (by norm_num))
  intro g g_smooth g_cpt
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := g_cpt.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let φ := hg₁.toSchwartzMap hg₂
  calc
    _ = ∫ x, φ x • (𝓕⁻ F x) := by simp [φ]
    _ = ∫ x, (𝓕⁻ φ x) • F x := inv_dual F hi φ
    _ = Lp.toTemperedDistribution f (𝓕⁻ φ) := by
      rw [Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [hl.coeFn_toLp] with x hx
      rw [show f x = F x from hx]
    _ = (𝓕⁻ (Lp.toTemperedDistribution f)) φ := rfl
    _ = Lp.toTemperedDistribution (𝓕⁻ f) φ := by
      rw [Lp.fourierInv_toTemperedDistribution_eq]
    _ = _ := by simp [φ, f]

lemma inv_plancherel (F : ℝ → ℂ) (hi : Integrable F) (hl : MemLp F 2) :
    (∫ x, ‖𝓕⁻ F x‖ ^ 2) = ∫ x, ‖F x‖ ^ 2 := by
  let f := hl.toLp F
  calc
    _ = ∫ x, ‖(𝓕⁻ f) x‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [inv_agree F hi hl] with x hx
      rw [hx]
    _ = ∫ x, ‖f x‖ ^ 2 := by
      have hh : ⟪𝓕⁻ f, 𝓕⁻ f⟫ = ⟪f, f⟫ := by
        simpa only [FourierTransform.fourier_fourierInv_eq] using
          (Lp.inner_fourier_eq (𝓕⁻ f) (𝓕⁻ f)).symm
      rw [L2.inner_def, L2.inner_def] at hh
      apply Complex.ofRealLI.injective
      simpa [← LinearIsometry.integral_comp_comm, inner_self_eq_norm_sq_to_K] using hh
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hl.coeFn_toLp] with x hx
      rw [show f x = F x from hx]

end Spectral
end
end Plancherel

section Derivative
/-!
The L² inverse transform of ξ ↦ i ξ F(ξ) represents the distributional
derivative divided by 2π in Mathlib's Fourier normalization. No integrability
of the frequency-weighted data beyond L² is assumed.
-/
open MeasureTheory Filter Real SchwartzMap
open scoped FourierTransform ComplexInnerProductSpace

noncomputable section
namespace Spectral

lemma inv_deriv_test (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (𝓕⁻ (SchwartzMap.derivCLM ℂ ℂ φ)) x =
      (2 * π * Complex.I * (-x : ℝ)) * (𝓕⁻ φ x) := by
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe,
    Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg]
  change 𝓕 (deriv ⇑φ) (-x) = _
  rw [Real.fourier_deriv φ.integrable φ.differentiable
    (SchwartzMap.derivCLM ℂ ℂ φ).integrable]
  rfl

lemma derivative_energy (F : ℝ → ℂ) (hf : Allowed F) (hn : energy F = 1) :
    ∃ D : ℝ → ℂ, MemLp D 2 ∧ (∫ x, ‖D x‖^2) = 1 ∧
      ∀ φ : 𝓢(ℝ, ℂ), (∫ t, deriv φ t * 𝓕⁻ F t) =
        -(2*Real.pi:ℝ) • (∫ t, φ t * D t) := by
  let G : ℝ → ℂ := fun x => Complex.I * x * F x
  have hg : Measurable G := (measurable_const.mul Complex.continuous_ofReal.measurable).mul hf.m
  have hnorm : (fun x => ‖G x‖^2) = fun x => x^2 * ‖F x‖^2 := by
    funext x
    simp [G, mul_pow]
  have hl : MemLp G 2 := by
    apply (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr
    rw [hnorm]
    exact hf.w
  let g := hl.toLp G
  let d : Lp ℂ 2 (volume : Measure ℝ) := 𝓕⁻ g
  refine ⟨⇑d, Lp.memLp d, ?_, ?_⟩
  · calc
      _ = ∫ x, ‖g x‖ ^ 2 := by
        have hh : ⟪d, d⟫ = ⟪g, g⟫ := by
          simpa only [d, FourierTransform.fourier_fourierInv_eq] using
            (Lp.inner_fourier_eq d d).symm
        rw [L2.inner_def, L2.inner_def] at hh
        apply Complex.ofRealLI.injective
        simpa [← LinearIsometry.integral_comp_comm, inner_self_eq_norm_sq_to_K] using hh
      _ = ∫ x, ‖G x‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [hl.coeFn_toLp] with x hx
        rw [show g x = G x from hx]
      _ = 1 := by rw [hnorm]; exact hn
  · intro φ
    have heq : (∫ t, φ t * d t) = ∫ x, (𝓕⁻ φ x) * G x := by
      calc
        _ = Lp.toTemperedDistribution (𝓕⁻ g) φ := by
          rw [Lp.toTemperedDistribution_apply]
          rfl
        _ = (𝓕⁻ (Lp.toTemperedDistribution g)) φ := by
          rw [Lp.fourierInv_toTemperedDistribution_eq]
        _ = Lp.toTemperedDistribution g (𝓕⁻ φ) := rfl
        _ = _ := by
          rw [Lp.toTemperedDistribution_apply]
          apply integral_congr_ae
          filter_upwards [hl.coeFn_toLp] with x hx
          rw [show g x = G x from hx]
          rfl
    rw [heq, ← integral_smul]
    refine (inv_dual F hf.i (SchwartzMap.derivCLM ℂ ℂ φ)).trans ?_
    apply integral_congr_ae
    filter_upwards with x
    rw [inv_deriv_test]
    simp only [G, smul_eq_mul, Complex.real_smul, Complex.ofReal_neg,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring

end Spectral
end
end Derivative

section Angular
open MeasureTheory Filter
open scoped FourierTransform
noncomputable section
namespace Spectral

/-- The real part of the unitary inverse transform in angular frequency.
Mathlib uses cycles, so both the argument and prefactor change. -/
def signal (F : ℝ → ℂ) (t : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * (𝓕⁻ F (t / (2 * Real.pi))).re

def quartic (Q : ℝ → ℝ) := ∫ x, Q x ^ 4

lemma convolution_L2 (F : ℝ → ℂ) (hf : Allowed F) :
    MemLp (fun t => ∫ x, F x * F (t-x)) 2 := by
  have he : ∀ t, (∫ x, F x * F (t-x)) = ac F t :=
    fun t => (ac_convolution F hf.herm t).symm
  simp_rw [he]
  obtain ⟨hc,C,b⟩ := ac_regular F hf.l
  have hi : Integrable (ac F) := by
    have eq : ac F = fun t => ∫ x, F x * F (t-x) := (funext he).symm
    rw [eq]
    exact hf.i.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hf.i
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  apply (hi.norm.const_mul C).mono' (hc.norm.pow 2).aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_of_nonneg (sq_nonneg _),sq]
  exact mul_le_mul_of_nonneg_right (b t) (norm_nonneg _)

lemma physical_score (F : ℝ → ℂ) (hf : Allowed F) :
    quartic (signal F) = (2 * Real.pi)⁻¹ * objective F := by
  let K := fun t => ∫ x, F x * F (t-x)
  have hi : Integrable K := hf.i.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hf.i
  have four : ∀ t, (𝓕⁻ F t).re ^ 4 = ‖𝓕⁻ K t‖^2 := by
    intro t
    rw [show 𝓕⁻ K t = (𝓕⁻ F t)^2 from wave_sq F hf t, norm_pow,
      show ‖𝓕⁻ F t‖ = |(𝓕⁻ F t).re| from by
        exact (congrArg norm (wave_real F hf t)).symm.trans (Complex.norm_real _),
      sq_abs]
    ring
  have ht : 0 < 2 * Real.pi := by positivity
  have hh : Real.sqrt (2*Real.pi) ^ 4 = (2*Real.pi)^2 := by
    rw [show 4 = 2*2 from rfl,pow_mul,Real.sq_sqrt ht.le]
  unfold quartic
  simp only [signal,mul_pow, four]
  rw [integral_const_mul,Measure.integral_comp_div (fun y => ‖𝓕⁻ K y‖^2),
    smul_eq_mul,abs_of_pos ht,inv_pow,hh,inv_plancherel K hi (convolution_L2 F hf)]
  change ((2 * Real.pi)^2)⁻¹ * (2 * Real.pi * objective F) = _
  field_simp

end Spectral
end
end Angular

section HighPass
open MeasureTheory Filter
open scoped FourierTransform
noncomputable section
namespace Spectral

/-- Fourier-coordinate definition of the real high-pass H¹ class with
unit derivative energy. The spectrum and the signal are taken up to null sets. -/
structure HighPass (Q : ℝ → ℝ) (F : ℝ → ℂ) : Prop where
  l : MemLp F 2
  herm : ∀ᵐ x : ℝ, F (-x) = star (F x)
  gap : ∀ᵐ x : ℝ, |x| < 1 → F x = 0
  unit : energy F = 1
  inverse : Q =ᵐ[volume] signal F

lemma high_of_allowed {F : ℝ → ℂ} (hf : Allowed F) (hn : energy F = 1) :
    HighPass (signal F) F :=
  ⟨hf.l, Eventually.of_forall hf.herm, Eventually.of_forall hf.gap, hn, EventuallyEq.rfl⟩

lemma representative {Q : ℝ → ℝ} {F : ℝ → ℂ} (h : HighPass Q F) :
    ∃ G, Allowed G ∧ energy G = 1 ∧ F =ᵐ[volume] G ∧ Q =ᵐ[volume] signal G := by
  let A := h.l.aestronglyMeasurable.mk F
  have hm : Measurable A := h.l.aestronglyMeasurable.measurable_mk
  have ha : F =ᵐ[volume] A := h.l.aestronglyMeasurable.ae_eq_mk
  let G := fun x : ℝ => if |x| < 1 then (0 : ℂ) else (A x + star (A (-x))) / 2
  have he : ∀ x, G (-x) = star (G x) := by
    intro x
    by_cases hx : |x| < 1 <;> simp [G,hx,add_comm]
  have hg : ∀ x, |x| < 1 → G x = 0 := fun x hx => if_pos hx
  have gm : Measurable G := by
    unfold G
    exact Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const)
      measurable_const ((hm.add (continuous_star.measurable.comp (hm.comp measurable_neg))).div_const _)
  have eg : F =ᵐ[volume] G := by
    filter_upwards [ha,(Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae ha,
      h.herm,h.gap] with x hx hy herm gap
    change F (-x) = A (-x) at hy
    by_cases b : |x| < 1
    · rw [gap b,hg x b]
    simp only [G, if_neg b, ← hx, ← hy, herm, star_star]
    ring
  have en : energy G = 1 := by
    rw [← h.unit]
    apply integral_congr_ae
    filter_upwards [eg] with x hx
    rw [hx]
  have hw : Integrable (fun x => x^2 * ‖G x‖^2) :=
    Integrable.of_integral_ne_zero (show energy G ≠ 0 by rw [en]; norm_num)
  refine ⟨G,⟨gm,weighted_l1 G gm hg hw,(memLp_congr_ae eg).mp h.l,he,hg,hw⟩,
    en,eg,h.inverse.trans ?_⟩
  have ef : 𝓕⁻ F = 𝓕⁻ G := by
    funext t
    rw [Real.fourierInv_eq,Real.fourierInv_eq]
    apply integral_congr_ae
    filter_upwards [eg] with y ey
    rw [ey]
  filter_upwards with x
  simp only [signal,ef]

/-- Any maximizer of the physical fourth moment has a strictly positive
continuous exterior magnitude representative, with its phase determined
up to translation and sign. -/
theorem phase_rigidity (Q : ℝ → ℝ) (F : ℝ → ℂ) (h : HighPass Q F)
    (maximal : ∀ (R : ℝ → ℝ) (B : ℝ → ℂ), HighPass R B → quartic R ≤ quartic Q) :
    (∃ V : ℝ → ℝ, ContinuousOn V {x | 1 < |x|} ∧
      (∀ x, 1 < |x| → 0 < V x) ∧ ∀ᵐ x : ℝ, 1 < |x| → ‖F x‖ = V x) ∧
    ∃ a σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ᵐ x : ℝ, F x = (σ : ℂ) * Complex.exp (↑a * ↑x * Complex.I) * ↑‖F x‖ := by
  obtain ⟨G,hg,hn,eg,eq⟩ := representative h
  have score : quartic Q = quartic (signal G) := by
    apply integral_congr_ae
    filter_upwards [eq] with x hx
    rw [hx]
  have best : ∀ B : ℝ → ℂ, Allowed B → energy B = 1 → objective B ≤ objective G := by
    intro B hb eb
    have le := maximal _ _ (high_of_allowed hb eb)
    rw [score,physical_score _ hb,physical_score _ hg] at le
    exact le_of_mul_le_mul_left le (by positivity)
  obtain ⟨⟨V,hv,pv,ev⟩,a,σ,sg,eu⟩ := rigidity G hg hn best
  refine ⟨⟨V,hv,pv,?_⟩,a,σ,sg,?_⟩
  · filter_upwards [eg,ev] with x hx ex
    rw [hx]
    exact ex
  · filter_upwards [eg,eu] with x hx ex
    rw [hx]
    exact ex

end Spectral
end
end HighPass

section Translate
open MeasureTheory Filter
open scoped FourierTransform
noncomputable section
namespace Spectral

lemma signal_shift {F G : ℝ → ℂ} {a σ : ℝ}
    (h : ∀ᵐ x : ℝ, F x = (σ : ℂ) * Complex.exp (↑a * ↑x * Complex.I) * G x)
    (t : ℝ) : signal F t = σ * signal G (t+a) := by
  have hi : 𝓕⁻ F (t/(2*Real.pi)) = (σ : ℂ) * 𝓕⁻ G ((t+a)/(2*Real.pi)) := by
    rw [Real.fourierInv_eq',Real.fourierInv_eq',← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [h] with x hx
    have e : ∀ u : ℝ, 2 * Real.pi * inner ℝ x (u / (2 * Real.pi)) = u * x := by
      intro u
      rw [RCLike.inner_apply', show (starRingEnd ℝ) x = x from rfl]
      field_simp
    simp only [e, smul_eq_mul, hx, Complex.ofReal_add, Complex.ofReal_mul, add_mul, Complex.exp_add]
    ring
  rw [signal, signal, hi, Complex.re_ofReal_mul]
  ring

/-- Two maximizers of equal Fourier magnitude are translates up to a sign. -/
theorem fixed_magnitude {Q R : ℝ → ℝ} {F G : ℝ → ℂ}
    (h : HighPass Q F) (k : HighPass R G)
    (hq : ∀ (S : ℝ → ℝ) (B : ℝ → ℂ), HighPass S B → quartic S ≤ quartic Q)
    (hr : ∀ (S : ℝ → ℝ) (B : ℝ → ℂ), HighPass S B → quartic S ≤ quartic R)
    (same : ∀ᵐ x : ℝ, ‖F x‖ = ‖G x‖) :
    ∃ a σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᵐ t : ℝ, Q t = σ * R (t+a) := by
  obtain ⟨a,s,hs,hf⟩ := (phase_rigidity Q F h hq).2
  obtain ⟨b,r,hr',hg⟩ := (phase_rigidity R G k hr).2
  refine ⟨a-b,s*r,by rcases hs with rfl|rfl <;> rcases hr' with rfl|rfl <;> norm_num,?_⟩
  have e : ∀ᵐ x : ℝ, F x = ((s*r : ℝ) : ℂ) * Complex.exp (↑(a-b) * ↑x * Complex.I) * G x := by
    filter_upwards [hf,hg,same] with x fx gx m
    rw [fx,gx,m,Complex.ofReal_mul]
    have he : Complex.exp (↑a * ↑x * Complex.I) =
        Complex.exp (↑(a-b) * ↑x * Complex.I) * Complex.exp (↑b * ↑x * Complex.I) := by
      rw [← Complex.exp_add,Complex.ofReal_sub]
      congr 1
      ring
    rw [he]
    rcases hr' with rfl|rfl <;> push_cast <;> ring
  filter_upwards [h.inverse,(measurePreserving_add_right volume (a-b)).quasiMeasurePreserving.ae
    k.inverse] with t ht ht'
  exact ht.trans ((signal_shift e t).trans (congrArg (fun z => s*r*z) ht'.symm))

end Spectral
end
end Translate

#print axioms PhaseEuler.equation
#print axioms Spectral.propagate
#print axioms exterior_character
#print axioms Spectral.rigidity
#print axioms Spectral.inv_plancherel
#print axioms Spectral.derivative_energy
#print axioms Spectral.physical_score
#print axioms Spectral.phase_rigidity
#print axioms Spectral.fixed_magnitude
