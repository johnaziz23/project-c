import ProjectC.Radical
import ProjectC.Triangular

/- Restatements in ordinary arithmetic without sequence-specific definitions. -/
namespace Reader

/-- A381803 has a missing noncoprime residue for every member of A126706.
The support condition spells out the equivalent condition rad(k) ∣ n. -/
theorem missing_residue (n : ℕ) (hn : 0 < n) (hs : ¬Squarefree n)
    (hp : ¬IsPrimePow n) : ∃ r < n, ¬Nat.Coprime r n ∧
      ∀ k : ℕ, 0 < k → (∀ p : ℕ, Nat.Prime p → p ∣ k → p ∣ n) → k % n ≠ r := by
  classical
  obtain ⟨r,h⟩ := Finset.card_pos.mp (ProjectC.Residues.A381803 n hn hs hp)
  unfold ProjectC.Residues.missing at h
  rw [Finset.mem_filter, Finset.mem_range] at h
  refine ⟨r,h.1,h.2.1,?_⟩
  intro k hk support eq
  apply h.2.2
  refine ⟨k,hk,?_,eq⟩
  have incl : k.primeFactors ⊆ n.primeFactors := by
    intro p e
    obtain ⟨pp,pk,_⟩ := Nat.mem_primeFactors.mp e
    exact Nat.mem_primeFactors.mpr ⟨pp,support p pp pk,hn.ne'⟩
  exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ incl) (Nat.prod_primeFactors_dvd n)

/-- The -1 case of A401860 stated with twice the triangular number. -/
theorem infinitely_many_failures :
    ∀ N : ℕ, ∃ n > N, ∀ k : ℕ, 0 < k → ∀ a b : ℕ,
    ¬ ((n+k = a*a ∧ 2*(n*k) = b*(b+1)) ∨
       (n*k = a*a ∧ 2*(n+k) = b*(b+1))) := by
  intro N
  refine ⟨49*N+13,by omega,?_⟩
  intro k hk a b e
  apply ProjectC.Triangular.progression (49*N+13) k (.inl (by omega))
  refine ⟨hk,a,b,?_⟩
  rw [pow_two]
  rcases e with ⟨x,y⟩|⟨x,y⟩
  · left; exact ⟨x,by omega⟩
  · right; exact ⟨x,by omega⟩

#print axioms missing_residue
#print axioms infinitely_many_failures
end Reader
