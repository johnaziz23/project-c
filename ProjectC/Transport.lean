import ProjectC.Mirror

noncomputable section
namespace ProjectC.Annulus
open ProjectC.Fold
open Real (pi)

lemma transport (k q u v : ℝ) (hk : 0 < k) (hq : 0 < q)
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ pi) (a b : ℂ) :
    ∃ A B : ℂ, ‖a‖ ≤ ‖A‖ ∧ ‖B‖ ≤ ‖b‖ ∧ ‖a-b‖ ≤ ‖A-B‖ ∧
      ‖A-X k q u‖ ≤ ‖a-X k q v‖ ∧ ‖B-Y k q u‖ ≤ ‖b-Y k q v‖ ∧
      (‖a‖ < ‖A‖ ∨ ‖A-X k q u‖ < ‖a-X k q v‖ ∨
        (A = a ∧ (coord k ((u+v)/2) a).im = 0)) ∧
      (‖B‖ < ‖b‖ ∨ ‖B-Y k q u‖ < ‖b-Y k q v‖ ∨ B = b) := by
  let m := (u+v)/2
  let f := coord k m
  obtain ⟨h,t,xr,xi,yr,yi,yj⟩ := angle k q u v hk hq hu huv hv
  obtain ⟨A,hA⟩ := lift_coord k m ⟨(f a).re, -|(f a).im|⟩
  obtain ⟨B,hB⟩ := lift_coord k m ⟨(f b).re, |(f b).im|⟩
  have fix (z w : ℂ) (e : f z = f w) : z = w := by
    have p := metric k m z w
    change ‖z-w‖^2 = Fold.sq ((f z).re - (f w).re) (f z).im (f w).im at p
    simp [e, Fold.sq] at p
    exact sub_eq_zero.mp p
  have ho := outer ((f a).re - (f 0).re) ((f a).re - (f (X k q v)).re) (f a).im _ _ h t
  have hi := inner ((f b).re - (f 0).re) ((f b).re - (f (Y k q v)).re) (f b).im _ _ h t
  have hs := separation ((f a).re - (f b).re) (f a).im (f b).im
  have rad (p : ℂ) : ‖p‖^2 =
      Fold.sq ((f p).re - (f 0).re) (f p).im (f 0).im := by
    simpa only [sub_zero] using metric k m p 0
  refine ⟨A,B, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), rad, rad, show f A = _ from hA]
    exact ho.1
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), rad, rad, show f B = _ from hB]
    exact hi.1
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), metric k m, metric k m, hA, hB]
    exact hs
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), metric k m, metric k m, hA, xr, xi]
    exact ho.2.1
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), metric k m, metric k m, hB, yr, yi, yj]
    exact hi.2.1
  · rcases ho.2.2 with e|e|e
    · left
      rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), rad, rad, show f A = _ from hA]
      exact e
    · right; left
      rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), metric k m, metric k m, hA, xr, xi]
      exact e
    · right; right
      refine ⟨fix A a ?_, e⟩
      rw [show f A = _ from hA]
      exact Complex.ext rfl (by simp [e])
  · rcases hi.2.2 with e|e|e
    · left
      rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), rad, rad, show f B = _ from hB]
      exact e
    · right; left
      rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), metric k m, metric k m, hB, yr, yi, yj]
      exact e
    · right; right
      apply fix
      rw [show f B = _ from hB]
      exact Complex.ext rfl (by simp [e])
end ProjectC.Annulus
