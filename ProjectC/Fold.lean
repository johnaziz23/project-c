import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Draft. Coordinates are chosen with the mirror as the horizontal axis.
The disk center has positive height h. The later targets have heights t, -t.
The earlier targets have heights -t, t. Horizontal coordinates are unchanged.
-/
namespace ProjectC.Fold

def sq (dx y z : ℝ) : ℝ := dx^2 + (y-z)^2

/-- Reflection in the horizontal axis, expressed by an exact distance gap. -/
theorem gap (dx y z : ℝ) :
    sq dx (-y) z - sq dx y z = 4*y*z := by
  unfold sq
  ring

/-- One fold. The result either moves the outer point strictly outside
or shortens the distance to the new target, except on the mirror. -/
theorem outer (o x a h t : ℝ) (hh : 0 < h) (ht : 0 < t) :
    sq o a h ≤ sq o (-|a|) h ∧
    sq x (-|a|) (-t) ≤ sq x a t ∧
    (sq o a h < sq o (-|a|) h ∨ sq x (-|a|) (-t) < sq x a t ∨ a = 0) := by
  unfold sq
  rcases lt_trichotomy a 0 with hn | hz | hp
  · rw [abs_of_neg hn]
    have e : x^2 + ((-(-a)) - (-t))^2 < x^2 + (a-t)^2 := by
      nlinarith [mul_neg_of_neg_of_pos hn ht]
    exact ⟨by simp, e.le, Or.inr (Or.inl e)⟩
  · subst a
    simp
  · rw [abs_of_pos hp]
    have e : o^2 + (a-h)^2 < o^2 + (-a-h)^2 := by
      nlinarith [mul_pos hp hh]
    exact ⟨e.le, by nlinarith, Or.inl e⟩

theorem inner (o y b h t : ℝ) (hh : 0 < h) (ht : 0 < t) :
    sq o (|b|) h ≤ sq o b h ∧
    sq y (|b|) t ≤ sq y b (-t) ∧
    (sq o (|b|) h < sq o b h ∨ sq y (|b|) t < sq y b (-t) ∨ b = 0) := by
  unfold sq
  rcases lt_trichotomy b 0 with hn | hz | hp
  · rw [abs_of_neg hn]
    have e : o^2 + (-b-h)^2 < o^2 + (b-h)^2 := by
      nlinarith [mul_neg_of_neg_of_pos hn hh]
    exact ⟨e.le, by nlinarith, Or.inl e⟩
  · subst b
    simp
  · rw [abs_of_pos hp]
    have e : y^2 + (b-t)^2 < y^2 + (b - (-t))^2 := by
      nlinarith [mul_pos hp ht]
    exact ⟨le_rfl, e.le, Or.inr (Or.inl e)⟩

theorem separation (d a b : ℝ) : sq d a b ≤ sq d (-|a|) (|b|) := by
  unfold sq
  have h : |a-b| ≤ |a| + |b| := abs_sub a b
  have e := pow_le_pow_left₀ (abs_nonneg (a-b)) h 2
  rw [sq_abs] at e
  nlinarith

/-- Ratio improvement when proceeding from a point toward the target until
the first circle crossing. The reverse triangle inequality gives htri. -/
theorem ray (n d m e : ℝ) (he : 0 < e) (hed : e < d)
    (hnd : d < n) (htri : n ≤ m + (d-e)) :
    n / d < m / e := by
  apply (div_lt_div_iff₀ (he.trans hed) he).mpr
  nlinarith [mul_pos (sub_pos.mpr hnd) (sub_pos.mpr hed),
    mul_le_mul_of_nonneg_right htri (he.trans hed).le]

/-- If the old ratio is at most one, any new ratio above one suffices. -/
theorem fallback (n d m e : ℝ) (hd : 0 < d) (he : 0 < e)
    (hnd : n ≤ d) (hem : e < m) :
    n / d < m / e :=
  lt_of_le_of_lt ((div_le_one hd).mpr hnd) ((one_lt_div he).mpr hem)

/-- Transfer a weak comparison to an arbitrary earlier angle. Only
angles whose two boundary points are fixed by the mirror may give equality. -/
theorem two_steps {A : Type*} (L M R : A → ℝ) (u v : A → Prop)
    (step₁ : ∀ p, u p ∨ ∃ q, R p < M q)
    (fixed₁ : ∀ p, u p → R p = M p)
    (step₂ : ∀ p, v p ∨ ∃ q, M p < L q)
    (fixed₂ : ∀ p, v p → M p = L p)
    (disjoint : ∀ p, u p → v p → False) :
    ∀ p, ∃ q, R p < L q := by
  intro p
  rcases step₁ p with hu | ⟨q, hq⟩
  · rcases step₂ p with hv | ⟨w, hw⟩
    · exact (disjoint p hu hv).elim
    · exact ⟨w, (fixed₁ p hu).trans_lt hw⟩
  · rcases step₂ q with hv | ⟨w, hw⟩
    · exact ⟨q, hq.trans_eq (fixed₂ q hv)⟩
    · exact ⟨w, hq.trans hw⟩

#print axioms gap
#print axioms outer
#print axioms inner
#print axioms separation
#print axioms ray
#print axioms fallback
#print axioms two_steps
end ProjectC.Fold
