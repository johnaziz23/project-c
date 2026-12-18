import ProjectC.Rainio

/- A reader's statement using distances, two quantified boundary points and
an explicit comparison of two angles. No project-specific definitions. -/
open Complex
noncomputable section
namespace Reader

def M (r k q θ : ℝ) : ℝ :=
  let x := (q : ℂ) * exp ((θ : ℂ) * I) + k
  let y := (q : ℂ) * exp (((Real.pi + θ : ℝ) : ℂ) * I) + k
  sSup {w : ℝ | ∃ a b : ℂ, ‖a‖ = 1 ∧ ‖b‖ = r ∧
    w = dist a b * dist x y / (dist a x * dist b y)}

lemma translate (r k q θ : ℝ) : M r k q θ =
    sSup (ProjectC.Annulus.value k q θ '' ProjectC.Annulus.circles r) := by
  unfold M
  apply congrArg sSup
  ext w
  simp only [Set.mem_setOf_eq, Set.mem_image, ProjectC.Annulus.member,
    ProjectC.Annulus.value, ProjectC.Annulus.cross, dist_eq_norm]
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    exact ⟨(a,b),⟨ha,hb⟩,h.symm⟩
  · rintro ⟨⟨a,b⟩,⟨ha,hb⟩,h⟩
    exact ⟨a,b,ha,hb,h.symm⟩

theorem rainio (r k q u v : ℝ) (hr : 0 < r) (rk : r < k) (k1 : k < 1)
    (hq : 0 < q) (q1 : q < k-r) (q2 : q < 1-k)
    (hu : 0 ≤ u) (uv : u < v) (hv : v ≤ Real.pi/2) :
    M r k q v < M r k q u := by
  rw [translate, translate]
  exact ProjectC.Annulus.conjecture_4_3 r k q hr rk k1 hq (lt_min q1 q2)
    ⟨hu,uv.le.trans hv⟩ ⟨hu.trans uv.le,hv⟩ uv

#print axioms rainio
end Reader
