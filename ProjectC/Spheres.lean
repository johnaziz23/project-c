import ProjectC.Recovery

namespace ProjectC.Fold

/-- Simultaneous return to the two boundary spheres. The ordered ratio
strictly improves whenever at least one point was off its sphere. -/
theorem spheres {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B X Y : E) (r : ℝ) (ha : 1 ≤ ‖A‖) (hb : ‖B‖ ≤ r)
    (hx : r < ‖X‖) (hx' : ‖X‖ < 1) (hy : r < ‖Y‖) (hy' : ‖Y‖ < 1)
    (off : 1 < ‖A‖ ∨ ‖B‖ < r) :
    ∃ a b : E, ‖a‖ = 1 ∧ ‖b‖ = r ∧
      ‖A-B‖ / (‖A-X‖ * ‖B-Y‖) < ‖a-b‖ / (‖a-X‖ * ‖b-Y‖) := by
  have div_div_eq_div_mul (u v w : ℝ) : u / v / w = u / (v*w) := by
    simp [div_eq_mul_inv, mul_assoc, mul_comm]
  have first : ∃ a : E, ‖a‖ = 1 ∧
      (‖A-B‖ / ‖A-X‖ < ‖a-B‖ / ‖a-X‖ ∨ (A = a ∧ ‖B‖ < r)) := by
    rcases ha.eq_or_lt with h|h
    · exact ⟨A, h.symm, .inr ⟨rfl, off.resolve_left (by rw [h]; exact lt_irrefl _)⟩⟩
    obtain ⟨a, e, t⟩ := recover_outer A B X h (hb.trans_lt hx) hx'
    exact ⟨a, e, .inl t⟩
  obtain ⟨a, e, t⟩ := first
  have py : 0 < ‖B-Y‖ := by rw [norm_sub_rev]; linarith [norm_sub_norm_le Y B]
  have px : 0 < ‖a-X‖ := by linarith [norm_sub_norm_le a X]
  rcases hb.eq_or_lt with h|h
  · refine ⟨a, B, e, h, ?_⟩
    rw [← div_div_eq_div_mul, ← div_div_eq_div_mul]
    exact div_lt_div_of_pos_right (t.resolve_right (fun g => g.2.ne h)) py
  obtain ⟨b, f, u⟩ := recover_inner B a Y r h e hy hy'
  refine ⟨a, b, e, f, ?_⟩
  have w : ‖A-B‖ / ‖A-X‖ ≤ ‖a-B‖ / ‖a-X‖ := by
    rcases t with t|⟨rfl,_⟩
    · exact t.le
    exact le_rfl
  rw [norm_sub_rev B a, norm_sub_rev b a] at u
  have s := div_le_div_of_nonneg_right w py.le
  have z := div_lt_div_of_pos_right u px
  rw [div_div_eq_div_mul, div_div_eq_div_mul] at s z
  rw [mul_comm ‖B-Y‖, mul_comm ‖b-Y‖] at z
  exact s.trans_lt z

#print axioms spheres
end ProjectC.Fold
