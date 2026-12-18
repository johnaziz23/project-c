import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ProjectC.Halving

/-- A certificate using two kinds of legal moves. Halve any positive
even prefix, or halve the 12 in a leading 112, giving 16. In either
case s denotes exactly j trailing digits, padded on the left. -/
inductive Collapses : ℕ → Prop where
  | one : Collapses 1
  | step (p j s : ℕ) (hp : 0 < p) (hs : s < 10^j)
      (rest : Collapses (p*10^j+s)) : Collapses (2*p*10^j+s)

  | inside (j s : ℕ) (hs : s < 10^j)
      (rest : Collapses (16*10^j+s)) : Collapses (112*10^j+s)

lemma positive {x : ℕ} (h : Collapses x) : 0 < x := by
  cases h with
  | one => decide
  | step p j s hp _ _ => exact Nat.add_pos_left (Nat.mul_pos (by omega) (by positivity)) _

  | inside j s _ _ => positivity

lemma twice {x : ℕ} (h : Collapses x) : Collapses (2*x) := by
  simpa using Collapses.step x 0 0 (positive h) (by decide) (by simpa using h)

lemma append {x d : ℕ} (h : Collapses x) (hd : d < 100)
    (base : Collapses (100+d)) : Collapses (100*x+d) := by
  induction h with
  | one => simpa using base
  | step p j s hp hs _ ih =>
    have bound : 100*s+d < 10^(j+2) := by rw [pow_add]; omega
    rw [show 100*(2*p*10^j+s)+d = 2*p*10^(j+2)+(100*s+d) by ring]
    apply Collapses.step p (j+2) _ hp bound
    rw [show p*10^(j+2)+(100*s+d) = 100*(p*10^j+s)+d by ring]
    exact ih

  | inside j s hs _ ih =>
    have bound : 100*s+d < 10^(j+2) := by rw [pow_add]; omega
    rw [show 100*(112*10^j+s)+d = 112*10^(j+2)+(100*s+d) by ring]
    apply Collapses.inside _ _ bound
    rw [show 16*10^(j+2)+(100*s+d) = 100*(16*10^j+s)+d by ring]
    exact ih

lemma block12 : Collapses 112 := by
  have h : Collapses 16 := twice (twice (twice (twice .one)))
  -- 112 -> 16 -> 8 -> 4 -> 2 -> 1 uses an internal suffix 12.
  exact Collapses.inside 0 0 (by decide) h

lemma block28 : Collapses 128 :=
  twice (twice (twice (twice (twice (twice (twice .one))))))

/-- Modulo any integer coprime to ten, the two allowed suffixes
generate every residue, even though we only need zero. -/
theorem all_residues (n : ℕ) [NeZero n] (h2 : Nat.Coprime 2 n) (h5 : Nat.Coprime 5 n)
    (z : ZMod n) : ∃ x : ℕ, Collapses x ∧ (x : ZMod n) = z := by
  let S : Set (ZMod n) := {y | ∃ x : ℕ, Collapses x ∧ (x : ZMod n) = y}
  have h100 : IsUnit (100 : ZMod n) := by
    simpa using (ZMod.isUnit_iff_coprime 100 n).mpr ((h2.mul_left h5).pow_left 2)
  have h16 : IsUnit (16 : ZMod n) := by
    simpa using (ZMod.isUnit_iff_coprime 16 n).mpr (h2.pow_left 4)
  have f : Set.MapsTo (fun x => 100*x+12) S S := by
    rintro _ ⟨x,h,rfl⟩
    exact ⟨_,append h (by decide : 12 < 100) block12,by push_cast; rfl⟩
  have inj : Set.InjOn (fun x => 100*x+12) S := by
    intro x _ y _ e
    exact h100.mul_right_inj.mp (add_right_cancel e)
  have onto := ((S.toFinite.injOn_iff_bijOn_of_mapsTo f).mp inj).surjOn
  have shift (y : ZMod n) (hy : y ∈ S) : y+16 ∈ S := by
    obtain ⟨_,⟨x,h,rfl⟩,rfl⟩ := onto hy
    exact ⟨_,append h (by decide : 28 < 100) block28,by push_cast; ring⟩
  have gen (t : ℕ) : (1:ZMod n)+16*t ∈ S := by
    induction t with
    | zero => simp only [Nat.cast_zero,mul_zero,add_zero]; exact ⟨1,.one,by simp⟩
    | succ t ih => rw [Nat.cast_succ,mul_add,mul_one,← add_assoc]; exact shift _ ih
  obtain ⟨u,hu⟩ := h16.exists_right_inv
  have hz := gen (u*(z-1)).val
  rw [ZMod.natCast_zmod_val, ← mul_assoc, hu, one_mul, add_sub_cancel] at hz
  exact hz

/-- The question in OEIS A389141. -/
theorem A389141 (n : ℕ) (hn : 0 < n) (h5 : ¬5 ∣ n) :
    ∃ k : ℕ, 0 < k ∧ Collapses (k*n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : 2 ∣ n
    · obtain ⟨m,rfl⟩ := h
      obtain ⟨k,hk,e⟩ := ih m (by omega) (by omega)
        (fun d => h5 (dvd_mul_of_dvd_right d 2))
      exact ⟨k,hk,by rw [mul_left_comm]; exact twice e⟩
    haveI : NeZero n := ⟨hn.ne'⟩
    obtain ⟨x,hx,hz⟩ := all_residues n (Nat.prime_two.coprime_iff_not_dvd.mpr h)
      ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5) 0
    obtain ⟨k,rfl⟩ := (ZMod.natCast_eq_zero_iff x n).mp hz
    exact ⟨k,Nat.pos_of_mul_pos_left (positive hx),by rw [mul_comm]; exact hx⟩

/-- Concatenate the optional initial digits, the usual decimal expansion
of a positive middle block, and a suffix of fixed length j. -/
def join (left middle j right : ℕ) :=
  (left * 10^(Nat.digits 10 middle).length + middle) * 10^j + right

def Move (x y : ℕ) : Prop :=
  ∃ left p j right : ℕ, 0 < p ∧ right < 10^j ∧
    x = join left (2*p) j right ∧ y = join left p j right

lemma legal {x : ℕ} (h : Collapses x) : Relation.ReflTransGen Move x 1 := by
  induction h with
  | one => exact .refl
  | step p j s hp hs _ ih =>
    exact .head ⟨0,p,j,s,hp,hs,by simp [join],by simp [join]⟩ ih
  | inside j s hs _ ih =>
    exact .head ⟨1,6,j,s,by decide,hs,rfl,rfl⟩ ih

theorem reachable (n : ℕ) (hn : 0 < n) (h5 : ¬5 ∣ n) :
    ∃ k : ℕ, 0 < k ∧ Relation.ReflTransGen Move (k*n) 1 := by
  obtain ⟨k,hk,h⟩ := A389141 n hn h5
  exact ⟨k,hk,legal h⟩

#print axioms reachable
#print axioms A389141
end ProjectC.Halving
