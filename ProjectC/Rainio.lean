import ProjectC.Comparison

noncomputable section
namespace ProjectC.Annulus
open Real (pi)
open Complex (I)

/-- The ordered absolute cross-ratio |a,x,b,y|. -/
def cross (a x b y : ℂ) : ℝ :=
  ‖a-b‖ * ‖x-y‖ / (‖a-x‖ * ‖b-y‖)

def value (k q u : ℝ) (p : ℂ × ℂ) : ℝ :=
  cross p.1 (q * Complex.exp (u * I) + k) p.2
    (q * Complex.exp (((pi + u : ℝ) : ℂ) * I) + k)

def circles (r : ℝ) := Metric.sphere (0 : ℂ) 1 ×ˢ Metric.sphere (0 : ℂ) r

lemma member {p : ℂ × ℂ} {r : ℝ} : p ∈ circles r ↔ ‖p.1‖ = 1 ∧ ‖p.2‖ = r := by
  simp [circles]

lemma formula (k q u : ℝ) (hq : 0 < q) (p : ℂ × ℂ) :
    value k q u p = (2*q) * ratio k q u p.1 p.2 := by
  have y : (q : ℂ) * Complex.exp (((pi + u : ℝ) : ℂ) * I) + k = Y k q u := by
    change (q : ℂ) * dir (pi + u) + k = _
    rw [plus, show dir pi = -1 from Complex.exp_pi_mul_I, Y]
    ring
  have x : (q : ℂ) * Complex.exp (u * I) + k = X k q u := add_comm _ _
  have d : ‖X k q u - Y k q u‖ = 2*q := by
    rw [show X k q u - Y k q u = ((2*q : ℝ) : ℂ) * dir u by
          unfold X Y; push_cast; ring,
        norm_mul, unit, mul_one, Complex.norm_of_nonneg (by positivity)]
  unfold value cross ratio
  rw [x,y,d,mul_div_assoc',mul_comm (2*q)]

lemma attained {r k q : ℝ} (H : Params r k q) (u : ℝ) :
    ∃ p ∈ circles r, IsGreatest (value k q u '' circles r) (value k q u p) := by
  have compact : IsCompact (circles r) :=
    (isCompact_sphere (0 : ℂ) 1).prod (isCompact_sphere (0 : ℂ) r)
  have ne : (circles r).Nonempty := by
    refine ⟨(1,r), member.mpr ?_⟩
    exact ⟨norm_one, Complex.norm_of_nonneg H.hr.le⟩
  have cont : ContinuousOn (value k q u) (circles r) := by
    rw [show value k q u = fun p => (2*q) * ratio k q u p.1 p.2 from funext (formula k q u H.hq)]
    unfold ratio
    apply continuousOn_const.mul
    apply ContinuousOn.div
    · exact (continuous_fst.sub continuous_snd).norm.continuousOn
    · exact (((continuous_fst.sub continuous_const).norm).mul
        (continuous_snd.sub continuous_const).norm).continuousOn
    intro p hp
    obtain ⟨ha,hb⟩ := member.mp hp
    obtain ⟨a,b,_⟩ := pos H u ha.ge hb.le
    exact (mul_pos a b).ne'
  obtain ⟨p,hp,hm⟩ := compact.exists_isMaxOn ne cont
  refine ⟨p,hp,⟨p,hp,rfl⟩,?_⟩
  rintro _ ⟨b,hb,rfl⟩
  exact hm hb

/-- Strict decrease of the ordered supremum on the entire half-turn. -/
theorem half_turn (r k q : ℝ) (hr : 0 < r) (rk : r < k) (hk : k < 1)
    (hq : 0 < q) (bound : q < min (k-r) (1-k)) :
    StrictAntiOn (fun u => sSup (value k q u '' circles r)) (Set.Icc 0 pi) := by
  have H : Params r k q := ⟨hr,rk,hk,hq,bound⟩
  intro u hu v hv huv
  obtain ⟨p,hp,hmax⟩ := attained H v
  obtain ⟨z,_,hz⟩ := attained H u
  obtain ⟨ha,hb⟩ := member.mp hp
  obtain ⟨c,d,hc,hd,e⟩ := strict_pair H hu.1 huv hv.2 ha hb
  simp only [hmax.csSup_eq,hz.csSup_eq]
  apply lt_of_lt_of_le _ (hz.2 (show value k q u (c,d) ∈ value k q u '' circles r from
    ⟨(c,d),member.mpr ⟨hc,hd⟩,rfl⟩))
  rw [formula _ _ _ hq,formula _ _ _ hq]
  exact mul_lt_mul_of_pos_left e (by positivity)

/-- Oona Rainio, Intrinsic metrics in ring domains (2022), Conjecture 4.3. -/
theorem conjecture_4_3 (r k q : ℝ) (hr : 0 < r) (rk : r < k) (hk : k < 1)
    (hq : 0 < q) (bound : q < min (k-r) (1-k)) :
    StrictAntiOn (fun u : ℝ => sSup ((fun p : ℂ × ℂ =>
      ‖p.1-p.2‖ * ‖((q : ℂ) * Complex.exp (u * I) + k) -
        (q * Complex.exp (((pi + u : ℝ) : ℂ) * I) + k)‖ /
        (‖p.1 - (q * Complex.exp (u * I) + k)‖ *
         ‖p.2 - (q * Complex.exp (((pi + u : ℝ) : ℂ) * I) + k)‖))
      '' (Metric.sphere (0 : ℂ) 1 ×ˢ Metric.sphere (0 : ℂ) r))) (Set.Icc 0 (pi/2)) :=
  (half_turn r k q hr rk hk hq bound).mono
    (Set.Icc_subset_Icc_right (by linarith [Real.pi_pos]))

#print axioms conjecture_4_3
#print axioms half_turn
end ProjectC.Annulus
