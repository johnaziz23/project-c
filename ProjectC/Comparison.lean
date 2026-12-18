import ProjectC.Transport

noncomputable section
namespace ProjectC.Annulus
open Real (pi)

structure Params (r k q : ℝ) : Prop where
  hr : 0 < r
  rk : r < k
  hk : k < 1
  hq : 0 < q
  bound : q < min (k-r) (1-k)

variable {r k q : ℝ}

lemma bounds (H : Params r k q) (u : ℝ) :
    r < ‖X k q u‖ ∧ ‖X k q u‖ < 1 ∧ r < ‖Y k q u‖ ∧ ‖Y k q u‖ < 1 := by
  have a := lt_min_iff.mp H.bound
  have p : ‖(k : ℂ)‖ = k := Complex.norm_of_nonneg (H.hr.trans H.rk).le
  have b : ‖(q : ℂ)*dir u‖ = q := by rw [norm_mul, unit, mul_one, Complex.norm_of_nonneg H.hq.le]
  have lo := norm_sub_norm_le (k : ℂ) (-(q*dir u))
  rw [norm_neg, sub_neg_eq_add] at lo
  unfold X Y
  exact ⟨by linarith, by linarith [norm_add_le (k : ℂ) (q*dir u)],
    by linarith [norm_sub_norm_le (k : ℂ) (q*dir u)],
    by linarith [norm_sub_le (k : ℂ) (q*dir u)]⟩

def ratio (k q u : ℝ) (a b : ℂ) :=
   ‖a-b‖ / (‖a-X k q u‖ * ‖b-Y k q u‖)

lemma pos (H : Params r k q) (u : ℝ) {a b : ℂ} (ha : 1 ≤ ‖a‖) (hb : ‖b‖ ≤ r) :
    0 < ‖a-X k q u‖ ∧ 0 < ‖b-Y k q u‖ ∧ 0 < ‖a-b‖ := by
  obtain ⟨_,x,y,_⟩ := bounds H u
  refine ⟨by linarith [norm_sub_norm_le a (X k q u)], ?_,
    by linarith [norm_sub_norm_le a b,H.rk,H.hk]⟩
  rw [norm_sub_rev]
  linarith [norm_sub_norm_le (Y k q u) b]

lemma step (H : Params r k q) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ pi)
    {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = r) :
    ((coord k ((u+v)/2) a).im = 0 ∧ ratio k q v a b ≤ ratio k q u a b) ∨
    ∃ c d : ℂ, ‖c‖ = 1 ∧ ‖d‖ = r ∧ ratio k q v a b < ratio k q u c d := by
  obtain ⟨A,B,e,f,g,x,y,l,s⟩ := transport k q u v (H.hr.trans H.rk) H.hq hu huv hv a b
  have hA := ha.ge.trans e
  have hB := f.trans hb.le
  obtain ⟨p,t,_⟩ := pos H u hA hB
  obtain ⟨_,w,z⟩ := pos H v ha.ge hb.le
  have D := mul_pos p t
  have weak : ratio k q v a b ≤ ratio k q u A B :=
    div_le_div₀ (norm_nonneg _) g D (mul_le_mul x y t.le (norm_nonneg _))
  by_cases off : 1 < ‖A‖ ∨ ‖B‖ < r
  · obtain ⟨i,j,m,n⟩ := bounds H u
    obtain ⟨c,d,hc,hd,better⟩ := Fold.spheres A B _ _ r hA hB i j m n off
    exact .inr ⟨c,d,hc,hd,weak.trans_lt better⟩
  push Not at off
  have improve (dlt : ‖A-X k q u‖ * ‖B-Y k q u‖ < ‖a-X k q v‖ * ‖b-Y k q v‖) :
      ratio k q v a b < ratio k q u A B :=
    (div_lt_div_of_pos_left z D dlt).trans_le (div_le_div_of_nonneg_right g D.le)
  rcases l with l|l|⟨rfl,h⟩
  · exfalso; linarith [off.1]
  · exact .inr ⟨A,B,le_antisymm off.1 hA,le_antisymm hB off.2,
      improve ((mul_lt_mul_of_pos_right l t).trans_le (mul_le_mul_of_nonneg_left y (norm_nonneg _)))⟩
  rcases s with s|s|rfl
  · exfalso; linarith [off.2]
  · exact .inr ⟨_,B,ha,le_antisymm hB off.2,
      improve ((mul_lt_mul_of_pos_left s p).trans_le (mul_le_mul_of_nonneg_right x w.le))⟩
  exact .inl ⟨h,weak⟩

lemma strict_pair (H : Params r k q) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ pi)
    {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = r) :
    ∃ c d : ℂ, ‖c‖ = 1 ∧ ‖d‖ = r ∧ ratio k q v a b < ratio k q u c d := by
  let m := (u+v)/2
  have um : u < m := by unfold m; linarith
  have mv : m < v := by unfold m; linarith
  rcases step H (hu.trans um.le) mv hv ha hb with ⟨h,e⟩|⟨c,d,hc,hd,e⟩
  · rcases step H hu um (mv.le.trans hv) ha hb with ⟨j,_⟩|⟨c,d,hc,hd,w⟩
    · exact (axes k ((u+m)/2) ((m+v)/2) (H.hr.trans H.rk).le H.hk
        (by linarith) (by linarith) a ha j h).elim
    exact ⟨c,d,hc,hd,e.trans_lt w⟩
  rcases step H hu um (mv.le.trans hv) hc hd with ⟨_,f⟩|⟨p,t,hp,ht,f⟩
  · exact ⟨c,d,hc,hd,e.trans_le f⟩
  exact ⟨p,t,hp,ht,e.trans f⟩

end ProjectC.Annulus
