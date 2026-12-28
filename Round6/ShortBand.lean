import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

section ChordsBase
open Finset
noncomputable section
namespace Chords

abbrev Edge (m : ℕ) := ZMod (12*m) × ℕ

variable {m : ℕ} [NeZero m]

def band (m : ℕ) [NeZero m] : Finset (Edge m) :=
  univ ×ˢ Ico (2*m) (3*m)

def head (x : Edge m) : ZMod (12*m) := x.1 + x.2

/-- Strict cyclic alternation: one endpoint of y is strictly inside the
    forward arc of x; its other endpoint is strictly outside. -/
def cross (x y : Edge m) : Prop :=
  (0 < (y.1-x.1).val ∧ (y.1-x.1).val < x.2 ∧ x.2 < (head y-x.1).val) ∨
  (0 < (head y-x.1).val ∧ (head y-x.1).val < x.2 ∧ x.2 < (y.1-x.1).val)

instance (x y : Edge m) : Decidable (cross x y) := by
  unfold cross
  infer_instance

/-- Ordered partners; strict inequalities exclude endpoint coincidences. -/
def pairs (G : Finset (Edge m)) (x : Edge m) :=
  (G ×ˢ G).filter fun p =>
    cross x p.1 ∧ cross x p.2 ∧ cross p.1 p.2 ∧ cross p.2 p.1

/-- Every unordered partner pair yields two orders, exchanged by swap.
    Strict alternation excludes fixed points. -/
def T (G : Finset (Edge m)) : ℝ :=
  (G.sup (fun x => (pairs G x).card) : ℕ) / (2 : ℝ)

def Valid (G : Finset (Edge m)) : Prop :=
  (∀ e ∈ G, 2*m ≤ e.2 ∧ e.2 < 6*m) ∧
  (∀ i, (G.filter fun e => e.1 = i).card = m) ∧
  (∀ i, (G.filter fun e => head e = i).card = m)

def excess (G : Finset (Edge m)) : ℝ :=
  (∑ e ∈ G, (e.2 : ℝ)) / G.card / m - (5*(m : ℝ)-1)/(2*m)

@[simp] lemma mem_band {x : Edge m} :
    x ∈ band m ↔ 2*m ≤ x.2 ∧ x.2 < 3*m := by
  simp [band]

@[simp] lemma band_card : (band m).card = 12*m*m := by
  simp [band, ZMod.card, show 3*m - 2*m = m by omega]

end Chords
end
end ChordsBase

section ChordsCost
open Finset
noncomputable section
namespace Chords

/-- Exchange at a threshold: comparison only concerns unmatched lengths. -/
private lemma by_threshold (A B : Finset ℕ) (t : ℕ) (hc : A.card = B.card)
    (hl : ∀ a ∈ A \ B, a ≤ t) (hr : ∀ b ∈ B \ A, t ≤ b) :
    (∑ a ∈ A, (a : ℝ)) ≤ ∑ b ∈ B, (b : ℝ) := by
  have hA := sum_sdiff (f := fun a : ℕ => (a : ℝ)) (inter_subset_left : A ∩ B ⊆ A)
  have hB := sum_sdiff (f := fun a : ℕ => (a : ℝ)) (inter_subset_right : A ∩ B ⊆ B)
  rw [sdiff_inter_self_left] at hA
  rw [sdiff_inter_self_right] at hB
  rw [← hA, ← hB]
  apply add_le_add_left
  calc
    _ ≤ (A \ B).card • (t : ℝ) :=
      sum_le_card_nsmul _ _ _ fun a h => Nat.cast_le.mpr (hl a h)
    _ = (B \ A).card • (t : ℝ) := by rw [card_sdiff_comm hc]
    _ ≤ _ := card_nsmul_le_sum _ _ _ fun b h => Nat.cast_le.mpr (hr b h)

private lemma interval_sum (a b n : ℕ) (h : b - a = n) :
    (∑ x ∈ Ico a b, (x : ℝ)) = (n : ℝ)*a + n*(n-1)/2 := by
  have hR (k : ℕ) : (∑ i ∈ range k, (i : ℝ)) = (k : ℝ)*(k-1)/2 := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [sum_Ico_eq_sum_range, h]
  simp only [Nat.cast_add, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, hR]

/-- The maximal deleted lengths and minimal added lengths differ by k each. -/
lemma row_cost {m : ℕ} (S : Finset ℕ) (hc : S.card = m) (hl : ∀ s ∈ S, 2*m ≤ s) :
    (((Ico (2*m) (3*m) \ S).card : ℝ))^2 + (m : ℝ)*(5*m-1)/2 ≤
      ∑ s ∈ S, (s : ℝ) := by
  let B := Ico (2*m) (3*m)
  let k := (B \ S).card
  have hb : B.card = m := by unfold B; rw [Nat.card_Ico]; omega
  have hk : k ≤ m := (card_le_card (sdiff_subset (s := B) (t := S))).trans hb.le
  have hs : (S \ B).card = k := card_sdiff_comm (hc.trans hb.symm)
  have hL : (∑ a ∈ B \ S, (a : ℝ)) ≤ ∑ a ∈ Ico (3*m-k) (3*m), (a : ℝ) := by
    apply by_threshold _ _ (3*m-k)
    · change k = _
      rw [Nat.card_Ico]; omega
    · intro a ha
      simp only [B, mem_sdiff, mem_Ico] at ha
      omega
    · exact fun a ha => (mem_Ico.mp (mem_sdiff.mp ha).1).1
  have hR : (∑ a ∈ Ico (3*m) (3*m+k), (a : ℝ)) ≤ ∑ a ∈ S \ B, (a : ℝ) := by
    apply by_threshold _ _ (3*m+k)
    · rw [Nat.card_Ico, hs]; omega
    · exact fun a ha => (mem_Ico.mp (mem_sdiff.mp ha).1).2.le
    · intro a ha
      have := hl a (mem_sdiff.mp (mem_sdiff.mp ha).1).1
      simp only [B, mem_sdiff, mem_Ico] at ha
      omega
  rw [interval_sum _ _ k (by omega), Nat.cast_sub (by omega : k ≤ 3*m)] at hL
  rw [interval_sum _ _ k (by omega)] at hR
  have hB := sum_sdiff (f := fun a : ℕ => (a : ℝ)) (inter_subset_left : B ∩ S ⊆ B)
  have hS := sum_sdiff (f := fun a : ℕ => (a : ℝ)) (inter_subset_right : B ∩ S ⊆ S)
  rw [sdiff_inter_self_left, show (∑ a ∈ B, (a : ℝ)) = _ from
    interval_sum (2*m) (3*m) m (by omega)] at hB
  rw [sdiff_inter_self_right] at hS
  push_cast at hL hR hB
  change (k : ℝ)^2 + _ ≤ _
  linarith only [hL, hR, hB, hS]

variable {m : ℕ}

def row (G : Finset (Edge m)) (i : ZMod (12*m)) : Finset ℕ :=
  (G.filter fun e => e.1 = i).image Prod.snd

@[simp] lemma mem_row {G : Finset (Edge m)} {i : ZMod (12*m)} {s : ℕ} :
    s ∈ row G i ↔ (i,s) ∈ G := by
  constructor
  · intro h
    obtain ⟨⟨j,r⟩, he, hr⟩ := mem_image.mp h
    obtain ⟨he, hj⟩ := mem_filter.mp he
    change j = i at hj
    change r = s at hr
    subst j r
    exact he
  · intro h; exact mem_image.mpr ⟨(i,s), mem_filter.mpr ⟨h, rfl⟩, rfl⟩

private lemma row_inj (G : Finset (Edge m)) (i : ZMod (12*m)) :
    Set.InjOn Prod.snd (↑(G.filter fun e => e.1 = i) : Set (Edge m)) := by
  intro a ha b hb h
  exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) h

variable [NeZero m]

lemma sum_rows (G : Finset (Edge m)) (f : ℕ → ℝ) :
    (∑ i, ∑ s ∈ row G i, f s) = ∑ e ∈ G, f e.2 := by
  rw [← sum_fiberwise G Prod.fst (fun e => f e.2)]
  exact sum_congr rfl fun i _ => sum_image (row_inj G i)

lemma card_rows (G : Finset (Edge m)) : (∑ i, (row G i).card) = G.card := by
  have h := sum_fiberwise G Prod.fst (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at h
  exact (sum_congr rfl fun i _ => card_image_iff.mpr (row_inj G i)).trans h

lemma valid_card {G : Finset (Edge m)} (hG : Valid G) : G.card = 12*m*m := by
  rw [← card_rows G]
  exact (sum_const_nat fun i _ => (card_image_iff.mpr (row_inj G i)).trans
    (hG.2.1 i)).trans (by rw [card_univ, ZMod.card])

def missing (G : Finset (Edge m)) (i : ZMod (12*m)) := (row (band m \ G) i).card

lemma missing_sum (G : Finset (Edge m)) : (∑ i, missing G i) = (band m \ G).card :=
  card_rows _

lemma cost_bound {G : Finset (Edge m)} (hG : Valid G) :
    (∑ i, (missing G i : ℝ)^2) ≤ 12 * (m : ℝ)^3 * excess G := by
  have h (i : ZMod (12*m)) : (missing G i : ℝ)^2 + (m : ℝ)*(5*m-1)/2 ≤
      ∑ s ∈ row G i, (s : ℝ) := by
    have he : row (band m \ G) i = Ico (2*m) (3*m) \ row G i := by ext s; simp
    rw [missing, he]
    exact row_cost _ ((card_image_iff.mpr (row_inj G i)).trans (hG.2.1 i))
      (fun s hs => (hG.1 (i,s) (mem_row.mp hs)).1)
  have ht := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, sum_rows] at ht
  rw [excess, valid_card hG]
  push_cast at ht ⊢
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  convert le_sub_iff_add_le.mpr ht using 1; field_simp

lemma total_missing_bound {G : Finset (Edge m)} (hG : Valid G) (h0 : 0 ≤ excess G) :
    ((band m \ G).card : ℝ) ≤ 12 * (m : ℝ)^2 * Real.sqrt (excess G) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ))
    (fun i => (missing G i : ℝ))
  simp only [one_mul, one_pow, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one] at h
  rw [← missing_sum, Nat.cast_sum, ← sq_le_sq₀ (by positivity) (by positivity)]
  apply h.trans
  apply (mul_le_mul_of_nonneg_left (cost_bound hG) (by positivity :
    0 ≤ ((12*m : ℕ) : ℝ))).trans
  rw [mul_pow, Real.sq_sqrt h0]
  push_cast
  exact le_of_eq (by ring)

lemma good_tail {G : Finset (Edge m)} (hG : Valid G) (h0 : 0 ≤ excess G) :
    ∃ i, (missing G i : ℝ) ≤ m * Real.sqrt (excess G) := by
  obtain ⟨i, _, hi⟩ := exists_min_image univ (missing G) univ_nonempty
  refine ⟨i, ?_⟩
  have ht := card_nsmul_le_sum univ (missing G) (missing G i) hi
  rw [missing_sum, card_univ, ZMod.card, smul_eq_mul] at ht
  have hc := (Nat.cast_le.mpr ht : ((12*m*missing G i : ℕ) : ℝ) ≤ _)
  push_cast at hc
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 12*(m : ℝ))
  exact (hc.trans (total_missing_bound hG h0)).trans (le_of_eq (by ring))

/-- A window of k+1 band lengths around s cannot be entirely absent. -/
lemma survivor {G : Finset (Edge m)} (i : ZMod (12*m)) (s : ℕ)
    (hs : 2*m ≤ s ∧ s < 3*m) (hk : missing G i < m) :
    ∃ t, (i,t) ∈ band m ∧ (i,t) ∈ G ∧ t ≤ s + missing G i ∧ s ≤ t + missing G i := by
  let k := missing G i
  let a := max (2*m) (s-k)
  have hn : ¬ Ico a (a+k+1) ⊆ row (band m \ G) i := by
    intro h
    have hh : (Ico a (a+k+1)).card ≤ k := card_le_card h
    rw [Nat.card_Ico] at hh
    omega
  obtain ⟨t,ht,ht'⟩ := not_subset.mp hn
  rw [mem_Ico] at ht
  change k < m at hk
  have hb : (i,t) ∈ band m := by rw [mem_band]; dsimp [a] at ht ⊢; omega
  rw [mem_row, mem_sdiff] at ht'
  refine ⟨t,hb,by by_contra hn; exact ht' ⟨hb,hn⟩,?_⟩
  unfold a k at ht
  omega

end Chords
end
end ChordsCost

section ChordsGeom
open Finset
noncomputable section
namespace Chords

variable {m : ℕ} [NeZero m]

def rot (d : ZMod (12*m)) (e : Edge m) : Edge m := (e.1+d, e.2)

omit [NeZero m] in
private lemma rot_inj (d : ZMod (12*m)) : Function.Injective (rot d) := by
  intro e f h
  simpa [rot, Prod.ext_iff] using h

@[simp] private lemma rot_mem (d : ZMod (12*m)) (e : Edge m) :
    rot d e ∈ band m ↔ e ∈ band m := by simp [rot]

omit [NeZero m] in
@[simp] private lemma rot_cross (d : ZMod (12*m)) (e f : Edge m) :
    cross (rot d e) (rot d f) ↔ cross e f := by
  have he : head (rot d f) = head f + d := by simp [head, rot, add_right_comm]
  unfold cross
  rw [he]
  simp [rot]

/-- Rotating the entire band transfers a maximum to any given tail. -/
lemma rotate_bound (i : ZMod (12*m)) (e : Edge m) :
    (pairs (band m) e).card ≤ (pairs (band m) (i,e.2)).card := by
  let d := i - e.1
  have h : (i,e.2) = rot d e := by simp [rot,d]
  rw [h]
  apply card_le_card_of_injOn (fun p => (rot d p.1, rot d p.2))
  · intro p hp
    simpa [pairs] using hp
  · intro p hp q hq h
    exact Prod.ext (rot_inj d (congrArg Prod.fst h)) (rot_inj d (congrArg Prod.snd h))

/-- Each endpoint in the swept interval, and each band length, specify
    at most two incident chords (depending on orientation). -/
def swept (i : ZMod (12*m)) (s t : ℕ) : Finset (Edge m) :=
  let P := Icc (min s t) (max s t) ×ˢ Ico (2*m) (3*m)
  (P.image fun p => (i + p.1, p.2)) ∪
    (P.image fun p => (i + p.1 - p.2, p.2))

omit [NeZero m] in
lemma swept_bound (i : ZMod (12*m)) {s t k : ℕ} (h : t ≤ s+k) (h' : s ≤ t+k) :
    (swept i s t).card ≤ 2*m*(k+1) := by
  let P := Icc (min s t) (max s t) ×ˢ Ico (2*m) (3*m)
  have hc : P.card ≤ (k+1)*m := by
    unfold P
    rw [card_product, Nat.card_Icc, Nat.card_Ico, show 3*m - 2*m = m by omega]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold swept
  exact (card_union_le _ _).trans ((Nat.add_le_add
    (card_image_le.trans hc) (card_image_le.trans hc)).trans (le_of_eq (by ring)))

lemma still_cross {i : ZMod (12*m)} {s t : ℕ} {e : Edge m} (he : e ∈ band m)
    (hn : e ∉ swept i s t) (hx : cross (i,s) e) : cross (i,t) e := by
  have ht : (e.1-i).val ∉ Icc (min s t) (max s t) := by
    intro h
    apply hn
    apply mem_union_left
    exact mem_image.mpr ⟨((e.1-i).val,e.2), mem_product.mpr
      ⟨h, mem_Ico.mpr (mem_band.mp he)⟩, by simp⟩
  have hh : (head e-i).val ∉ Icc (min s t) (max s t) := by
    intro h
    apply hn
    apply mem_union_right
    exact mem_image.mpr ⟨((head e-i).val,e.2), mem_product.mpr
      ⟨h, mem_Ico.mpr (mem_band.mp he)⟩, by simp [head]⟩
  rw [mem_Icc] at ht hh
  dsimp only [cross] at hx ⊢
  omega

/-- A pair can be lost only if one partner is missing or swept. -/
lemma pairs_bound (G : Finset (Edge m)) (i : ZMod (12*m)) {s t k : ℕ}
    (h : t ≤ s+k) (h' : s ≤ t+k) :
    (pairs (band m) (i,s)).card ≤ (pairs G (i,t)).card +
      2 * (2*m*(k+1) + (band m \ G).card) * (12*m*m) := by
  let D := swept i s t ∪ (band m \ G)
  have hc : D.card ≤ 2*m*(k+1) + (band m \ G).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (swept_bound i h h') _)
  have good (e : Edge m) (he : e ∈ band m) (hne : e ∉ D) (hx : cross (i,s) e) :
      e ∈ G ∧ cross (i,t) e := by
    refine ⟨?_,still_cross he (fun he' => hne (mem_union_left _ he')) hx⟩
    by_contra hn
    exact hne (mem_union_right _ (mem_sdiff.mpr ⟨he,hn⟩))
  have sub : pairs (band m) (i,s) ⊆ pairs G (i,t) ∪
      ((D ×ˢ band m) ∪ (band m ×ˢ D)) := by
    intro p hp
    obtain ⟨hp,hx,hy,hxy,hyx⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    by_cases hx' : p.1 ∈ D
    · exact mem_union_right _ (mem_union_left _ (mem_product.mpr ⟨hx',hb⟩))
    by_cases hy' : p.2 ∈ D
    · exact mem_union_right _ (mem_union_right _ (mem_product.mpr ⟨ha,hy'⟩))
    obtain ⟨ha',hx''⟩ := good p.1 ha hx' hx
    obtain ⟨hb',hy''⟩ := good p.2 hb hy' hy
    exact mem_union_left _ (mem_filter.mpr
      ⟨mem_product.mpr ⟨ha',hb'⟩, hx'',hy'',hxy,hyx⟩)
  apply ((card_le_card sub).trans (card_union_le _ _)).trans
  apply Nat.add_le_add_left
  apply (card_union_le _ _).trans
  rw [card_product,card_product,band_card,mul_comm (12*m*m),← two_mul,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)

end Chords
end
end ChordsGeom

section Chords
open Finset
noncomputable section
namespace Chords
variable {m : ℕ} [NeZero m] {G : Finset (Edge m)}

lemma excess_nonneg (hG : Valid G) : 0 ≤ excess G := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  exact (mul_nonneg_iff_of_pos_left (by positivity : 0 < 12*(m : ℝ)^3)).mp
    ((sum_nonneg fun _ _ => sq_nonneg _).trans (cost_bound hG))

/-- Stability for the worst triple-crossing load. Choose a least-damaged tail
    first; its own missing count supplies the radius of the length window. -/
theorem stability (hG : Valid G) (h0 : 0 ≤ excess G) (h1 : excess G < 1) :
    T (band m) - (m : ℝ)^4 * (168 * Real.sqrt (excess G) + 24/m) ≤ T G := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hm' : 0 < (m : ℝ) := by positivity
  have hb : (band m).Nonempty := card_pos.mp (by rw [band_card]; positivity)
  obtain ⟨e, he, hmax⟩ := exists_mem_eq_sup (band m) hb (fun x => (pairs (band m) x).card)
  obtain ⟨i,hi⟩ := good_tail hG h0
  have hk : missing G i < m := by
    have hu : Real.sqrt (excess G) < 1 := by nlinarith [Real.sq_sqrt h0]
    exact Nat.cast_lt.mp (hi.trans_lt (mul_lt_of_lt_one_right hm' hu))
  obtain ⟨t,_,ht,ht₁,ht₂⟩ := survivor i e.2 (mem_band.mp he) hk
  have hpair := (rotate_bound i e).trans (pairs_bound G i ht₁ ht₂)
  have hsup := le_sup (s := G) (f := fun x => (pairs G x).card) ht
  have hsum := Nat.cast_le (α := ℝ) |>.mpr (hpair.trans (Nat.add_le_add_right hsup _))
  push_cast at hsum
  have hcost : (2*(m : ℝ)*(missing G i + 1) + (band m \ G).card) * (12*m*m) ≤
      (m : ℝ)^4 * (168 * Real.sqrt (excess G) + 24/m) := by
    calc
      _ ≤ (2*(m : ℝ)*(m*Real.sqrt (excess G) + 1) + 12*(m : ℝ)^2*Real.sqrt (excess G))
          * (12*m*m) :=
        mul_le_mul_of_nonneg_right (add_le_add
          (mul_le_mul_of_nonneg_left (add_le_add_left hi _) (by positivity))
          (total_missing_bound hG h0)) (by positivity)
      _ = _ := by field_simp; ring
  unfold T
  rw [hmax]
  linarith only [hsum, hcost]

end Chords
end
end Chords

section ChordsLower
open Finset
noncomputable section
namespace Chords

private def encode (m : ℕ) (p : ℕ × ℕ) : Edge m := (↑p.1,p.2)

variable {m : ℕ}

/-- Alternation in a single chart, including the reverse test across the cut. -/
private lemma ordered_cross {a b s t : ℕ}
    (hab : a < b) (hs : b < a+s) (ht : a+s < b+t) (hN : b+t < 12*m) :
    cross (encode m (a,s)) (encode m (b,t)) ∧
    cross (encode m (b,t)) (encode m (a,s)) := by
  have forward (c d : ℕ) (hc : c ≤ d) (hd : d < 12*m) :
      ((d : ZMod (12*m))-c).val = d-c := by
    rw [← Nat.cast_sub hc, ZMod.val_natCast_of_lt (by omega)]
  have wrap : ((a : ZMod (12*m))-b).val = a+12*m-b := by
    rw [← ZMod.val_natCast_of_lt (show a+12*m-b < 12*m by omega),
      Nat.cast_sub (by omega : b ≤ a+12*m), Nat.cast_add, ZMod.natCast_self, add_zero]
  dsimp only [cross, head, encode]
  rw [← Nat.cast_add, ← Nat.cast_add, wrap,
      forward a b (by omega) (by omega), forward a (b+t) (by omega) hN,
      forward b (a+s) (by omega) (by omega)]
  omega

/-- Two disjoint windows for starts, one common window for lengths. -/
private lemma count_pairs (m : ℕ) [NeZero m] :
    (m/4)^4 ≤ (pairs (band m) (0,2*m)).card := by
  let q := m/4
  let L := Ico (2*m) (2*m+q)
  let P := (Ico q (2*q) ×ˢ L) ×ˢ (Ico m (m+q) ×ˢ L)
  have hp : P.card = q^4 := by
    simp only [P, L, card_product, Nat.card_Ico,
      show 2*q-q = q by omega, Nat.add_sub_cancel_left]
    ring
  have hq : 4*q ≤ m := by unfold q; omega
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  change q^4 ≤ _
  rw [← hp]
  apply card_le_card_of_injOn (fun p => (encode m p.1, encode m p.2))
  · rintro ⟨⟨a,s⟩,⟨b,t⟩⟩ hp'
    change ((a,s),(b,t)) ∈ P at hp'
    simp only [P, L, mem_product, mem_Ico] at hp'
    have hpa := (ordered_cross (m := m) (a := 0) (b := a) (s := 2*m) (t := s)
      (by omega) (by omega) (by omega) (by omega)).1
    have hpb := (ordered_cross (m := m) (a := 0) (b := b) (s := 2*m) (t := t)
      (by omega) (by omega) (by omega) (by omega)).1
    have hab := ordered_cross (m := m) (a := a) (b := b) (s := s) (t := t)
      (by omega) (by omega) (by omega) (by omega)
    have h0 : encode m (0,2*m) = (0,2*m) := by simp [encode]
    rw [h0] at hpa hpb
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨?_,?_⟩, hpa,hpb,hab⟩
    · simp only [mem_band, encode]; omega
    · simp only [mem_band, encode]; omega
  · rintro ⟨⟨a,s⟩,⟨b,t⟩⟩ hp' ⟨⟨c,u⟩,⟨d,v⟩⟩ hr' he
    change ((a,s),(b,t)) ∈ P at hp'
    change ((c,u),(d,v)) ∈ P at hr'
    simp only [P,L,mem_product,mem_Ico] at hp' hr'
    simp only [encode, Prod.mk.injEq] at he ⊢
    have inj (x y : ℕ) (hx : x < 12*m) (hy : y < 12*m)
        (h : (x : ZMod (12*m)) = y) : x = y := by
      simpa only [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] using
        congrArg ZMod.val h
    exact ⟨⟨inj _ _ (by omega) (by omega) he.1.1,he.1.2⟩,
      ⟨inj _ _ (by omega) (by omega) he.2.1,he.2.2⟩⟩

lemma band_lower [NeZero m] (hm : 4 ≤ m) : (m : ℝ)^4 ≤ 8192 * T (band m) := by
  have he : ((0,2*m) : Edge m) ∈ band m := by rw [mem_band]; dsimp; omega
  have h := (count_pairs m).trans (le_sup (f := fun x => (pairs (band m) x).card) he)
  have hq : m ≤ 8*(m/4) := by omega
  have h' := Nat.cast_le (α := ℝ) |>.mpr h
  have hq' := Nat.cast_le (α := ℝ) |>.mpr hq
  push_cast at h' hq'
  unfold T
  linarith only [h', pow_le_pow_left₀ (by positivity) hq' 4]

end Chords
end
end ChordsLower

section ChordsAsymptotic
open Filter Topology
noncomputable section
namespace Chords

lemma ratio_bound {m : ℕ} [NeZero m] {G : Finset (Edge m)}
    (hm : 4 ≤ m) (hG : Valid G) (h1 : excess G < 1) :
    1 - 8192 * (168 * Real.sqrt (excess G) + 24/m) ≤ T G / T (band m) := by
  have hm' : 0 < m := by omega
  have hp : 0 < T (band m) := by
    linarith only [band_lower hm, show 0 < (m : ℝ)^4 by positivity]
  rw [le_div_iff₀ hp]
  have he := mul_le_mul_of_nonneg_right (band_lower hm)
    (by positivity : 0 ≤ 168 * Real.sqrt (excess G) + 24/m)
  linarith only [he, stability hG (excess_nonneg hG) h1]

/-- No fixed fractional improvement as the excess tends to zero.  This
    formulation of the liminf lower bound needs no upper boundedness premise. -/
theorem asymptotic {ι : Type*} {l : Filter ι}
    {M : ι → ℕ} [∀ i, NeZero (M i)] {G : ∀ i, Finset (Edge (M i))}
    (hG : ∀ i, Valid (G i)) (hm : Tendsto M l atTop)
    (he : Tendsto (fun i => excess (G i)) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, 1 - ε ≤ T (G i) / T (band (M i)) := by
  have hnat : Tendsto (fun i => (M i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hm
  have hr : Tendsto (fun i => (24 : ℝ) / M i) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnat
  have hs : Tendsto (fun i => Real.sqrt (excess (G i))) l (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp he
  have hc : Tendsto (fun i => 8192 * (168 * Real.sqrt (excess (G i)) + 24 / M i))
      l (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (((hs.const_mul 168).add hr).const_mul 8192)
  filter_upwards [hm.eventually (eventually_ge_atTop 4),
    he.eventually (gt_mem_nhds zero_lt_one), hc.eventually (gt_mem_nhds hε)]
    with i hi hi' hi''
  exact (sub_le_sub_left (le_of_lt hi'') 1).trans (ratio_bound hi (hG i) hi')

end Chords
end
end ChordsAsymptotic

#print axioms Chords.excess_nonneg
#print axioms Chords.stability
#print axioms Chords.band_lower
#print axioms Chords.asymptotic
