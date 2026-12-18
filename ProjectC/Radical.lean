import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

namespace ProjectC.Residues

def rad (k : ℕ) := ∏ p ∈ k.primeFactors, p

/-- The residue set described by OEIS A381801. -/
def row (n : ℕ) : Set ℕ := {r | ∃ k : ℕ, 0 < k ∧ rad k ∣ n ∧ k % n = r}

noncomputable def missing (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter fun r => ¬Nat.Coprime r n ∧ r ∉ row n

/-- A prime occurring at least twice forces a specific missing residue
whenever n exceeds twice that prime. -/
theorem witness {p n : ℕ} (hp : p.Prime) (h : p*p ∣ n) (lt : 2*p < n) :
    n-p ∈ missing n := by
  classical
  have pp := hp.pos
  have pn : p ∣ n := dvd_trans (dvd_mul_right p p) h
  unfold missing
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨by omega, Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,Nat.dvd_sub pn (dvd_refl p),pn⟩, ?_⟩
  rintro ⟨k,hk,hr,hkmod⟩
  have nk : n ∣ k+p := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hkmod, Nat.mod_eq_of_lt (show p < n by omega),
      Nat.sub_add_cancel (show p ≤ n by omega), Nat.mod_self]
  have pk : p ∣ k := (Nat.dvd_add_iff_left (dvd_refl p)).mpr (pn.trans nk)
  obtain ⟨t,rfl⟩ := pk
  have ht : t ≠ 1 := by
    intro ht
    rw [ht,mul_one] at nk
    have := Nat.le_of_dvd (by omega : 0 < p+p) nk
    omega
  obtain ⟨q,hq,qt⟩ := Nat.exists_prime_and_dvd ht
  have qk : q ∣ p*t := dvd_mul_of_dvd_right qt _
  have qn : q ∣ n := dvd_trans (Finset.dvd_prod_of_mem (fun a : ℕ => a)
    (Nat.mem_primeFactors.mpr ⟨hq,qk,hk.ne'⟩)) hr
  have qp := (Nat.dvd_add_iff_right qk).mpr (qn.trans nk)
  have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp qp
  subst q
  have bad := (Nat.dvd_add_iff_right (Nat.mul_dvd_mul_left p qt)).mpr (h.trans nk)
  exact hp.not_dvd_one (Nat.dvd_of_mul_dvd_mul_left pp (by simpa using bad : p*p ∣ p*1))

/-- Michael De Vlieger's conjecture in A381803. -/
theorem A381803 (n : ℕ) (hn : 0 < n) (hs : ¬Squarefree n) (hpow : ¬IsPrimePow n) :
    0 < (missing n).card := by
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,h⟩ := hs
  have hlt : p*p < n := (Nat.le_of_dvd hn h).lt_of_ne (by
    intro e
    apply hpow
    rw [← e, ← pow_two]
    exact hp.isPrimePow.pow (by decide))
  exact Finset.card_pos.mpr ⟨n-p,witness hp h ((Nat.mul_le_mul_right p hp.two_le).trans_lt hlt)⟩

#print axioms A381803
end ProjectC.Residues
