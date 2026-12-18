import ProjectC.Fold
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Abel

namespace ProjectC.Fold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A sphere crossing improves a ratio above one, in either direction. -/
theorem crossing (P S T : E) (r : ℝ)
    (bracket : (‖T‖ < r ∧ r < ‖P‖) ∨ (‖P‖ < r ∧ r < ‖T‖))
    (high : ‖P-T‖ < ‖P-S‖) :
    ∃ Q : E, ‖Q‖ = r ∧ ‖P-S‖ / ‖P-T‖ < ‖Q-S‖ / ‖Q-T‖ := by
  let f := fun u : ℝ => ‖T + u • (P-T)‖
  have cont : ContinuousOn f (Set.Icc 0 1) :=
    (continuous_const.add (continuous_id.smul continuous_const)).norm.continuousOn
  have mem : r ∈ f '' Set.Ioo 0 1 := by
    rcases bracket with h|h
    · apply intermediate_value_Ioo zero_le_one cont
      simpa [Set.mem_Ioo, f, add_comm] using h
    · apply intermediate_value_Ioo' zero_le_one cont
      simpa [Set.mem_Ioo, f, add_comm] using h
  obtain ⟨u, ⟨hu, hu'⟩, eq⟩ := mem
  let Q := T + u • (P-T)
  have pos : 0 < ‖P-T‖ := norm_sub_pos_iff.mpr (by
    intro e; rw [e] at bracket; rcases bracket with h|h <;> exact (lt_asymm h.1 h.2))
  have d : ‖Q-T‖ = u * ‖P-T‖ := by
    simp [Q, norm_smul, Real.norm_eq_abs, abs_of_pos hu]
  have e : ‖P-Q‖ = (1-u)*‖P-T‖ := by
    rw [show P-Q = (1-u) • (P-T) by rw [sub_smul, one_smul]; unfold Q; abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hu')]
  refine ⟨Q, eq, ray _ _ _ _ (by rw [d]; exact mul_pos hu pos)
    (by rw [d]; exact mul_lt_of_lt_one_left pos hu') high ?_⟩
  have a := norm_add_le (P-Q) (Q-S)
  rw [sub_add_sub_cancel, e] at a
  rw [d]
  linarith

theorem recover_outer (A B X : E) (ha : 1 < ‖A‖) (hb : ‖B‖ < ‖X‖)
    (hx : ‖X‖ < 1) :
    ∃ a : E, ‖a‖ = 1 ∧ ‖A-B‖ / ‖A-X‖ < ‖a-B‖ / ‖a-X‖ := by
  by_cases high : ‖A-X‖ < ‖A-B‖
  · exact crossing A B X 1 (.inl ⟨hx, ha⟩) high
  have px := (norm_nonneg B).trans_lt hb
  let a := ‖X‖⁻¹ • X
  have na : ‖a‖ = 1 := by
    rw [show a = _ from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr px),
      inv_mul_cancel₀ px.ne']
  have d : ‖a-X‖ = 1 - ‖X‖ := by
    rw [show a-X = (‖X‖⁻¹ - 1) • X by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (one_lt_inv₀ px |>.mpr hx)),
      sub_mul, inv_mul_cancel₀ px.ne', one_mul]
  refine ⟨a, na, fallback _ _ _ _ ?_ (by rw [d]; linarith) (le_of_not_gt high) ?_⟩
  · linarith [norm_sub_norm_le A X]
  · linarith [norm_sub_norm_le a B]

theorem recover_inner (B a Y : E) (r : ℝ) (hb : ‖B‖ < r) (ha : ‖a‖ = 1)
    (hy : r < ‖Y‖) (hy' : ‖Y‖ < 1) :
    ∃ b : E, ‖b‖ = r ∧ ‖B-a‖ / ‖B-Y‖ < ‖b-a‖ / ‖b-Y‖ := by
  by_cases high : ‖B-Y‖ < ‖B-a‖
  · exact crossing B a Y r (.inr ⟨hb, hy⟩) high
  have hr := (norm_nonneg B).trans_lt hb
  let b := (-r) • a
  have nb : ‖b‖ = r := by simp [b, norm_smul, Real.norm_eq_abs, abs_of_pos hr, ha]
  have d : ‖b-a‖ = r+1 := by
    rw [show b-a = (-r-1) • a by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs, abs_of_neg (by linarith : -r-1 < 0), ha]
    ring
  refine ⟨b, nb, fallback _ _ _ _ ?_ ?_ (le_of_not_gt high) ?_⟩
  · rw [norm_sub_rev]; linarith [norm_sub_norm_le Y B]
  · rw [norm_sub_rev]; linarith [norm_sub_norm_le Y b]
  · linarith [norm_sub_le b Y]

#print axioms crossing
#print axioms recover_outer
#print axioms recover_inner
end ProjectC.Fold
