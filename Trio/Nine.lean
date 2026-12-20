prelude
import Init.Omega
import Init.Tactics
import Init.Data.Nat
import Init.Data.List
import Init.Grind
import Init.GrindInstances

namespace Nine
set_option maxHeartbeats 1500000

/-- Removing leading digit d leaves the suffix r, possibly with leading zeros. -/
def Split (x d p r : Nat) : Prop :=
  1 ≤ d ∧ d ≤ 9 ∧ r < 10^p ∧ x = d * 10^p + r

/-- s is the positive suffix of N. Use cross products for the exact ratios. -/
def Hit (N s k d : Nat) : Prop :=
  0 < k ∧ ¬ 10 ∣ k ∧ ∃ p r, Split (k*N) d p r ∧ 0 < r ∧ (k*N)*s = N*r

def Eligible (N s k : Nat) := ∃ d, Hit N s k d

theorem ordered (u v d p q : Nat) (hd : d>0) (hv : ¬ 10 ∣ v)
    (e : v*(d*10^p) = u*(d*10^q)) (le : p ≤ q) : u=v := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.pow_add] at e
  have pos := Nat.mul_pos hd (Nat.pow_pos (by decide : 0<10) (n:=p))
  have eq : v=u*10^t := Nat.eq_of_mul_eq_mul_right pos (by grind)
  cases t with
  | zero => simpa using eq.symm
  | succ t =>
    rw [Nat.pow_succ] at eq
    exact False.elim (hv ⟨u*10^t,by grind⟩)

theorem unique {N s u v d : Nat} (hn : N>0)
    (hu : Hit N s u d) (hv : Hit N s v d) : u=v := by
  obtain ⟨_,nu,p,r,⟨hd,_,_,xp⟩,_,ep⟩ := hu
  obtain ⟨_,nv,q,t,⟨_,_,_,xq⟩,_,eq⟩ := hv
  have er : r=u*s := Nat.eq_of_mul_eq_mul_left hn (by grind)
  have et : t=v*s := Nat.eq_of_mul_eq_mul_left hn (by grind)
  have a : v*(d*10^p+r)=v*(u*N) := by rw [xp]
  have b : u*(d*10^q+t)=u*(v*N) := by rw [xq]
  have e : v*(d*10^p) = u*(d*10^q) := by grind
  rcases Nat.le_total p q with h|h
  · exact ordered u v d p q hd nv e h
  · exact (ordered v u d q p hd nu e.symm h).symm

theorem count {N s : Nat} (hn : N>0) (ks ds : List Nat) (nd : ks.Nodup)
    (cover : ∀ k ∈ ks, ∃ d ∈ ds, Hit N s k d) : ks.length ≤ ds.length := by
  induction ks generalizing ds with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨d,mem,h⟩ := cover k (by simp)
    obtain ⟨out,rest⟩ := List.nodup_cons.mp nd
    have bound := ih (ds.erase d) rest (by
      intro j hj
      obtain ⟨e,he,hj'⟩ := cover j (by simp [hj])
      have ne : e ≠ d := by
        intro eq
        subst e
        exact out (unique hn hj' h ▸ hj)
      exact ⟨e,(List.mem_erase_of_ne ne).mpr he,hj'⟩)
    rw [List.length_erase_of_mem mem] at bound
    have := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

theorem A292684 (N s : Nat) (hn : N>0) (ks : List Nat) (nd : ks.Nodup)
    (all : ∀ k ∈ ks, Eligible N s k) : ks.length ≤ 9 := by
  apply count (s:=s) hn ks (List.range' 1 9) nd
  intro k hk
  obtain ⟨d,h⟩ := all k hk
  refine ⟨d,?_,h⟩
  obtain ⟨_,_,_,_,⟨a,b,_,_⟩,_⟩ := h
  rw [List.mem_range']
  exact ⟨d-1,by omega,by omega⟩

theorem sharp : Split 11 1 1 1 ∧ 1 ∣ 11 ∧
    ∀ k ∈ List.range' 1 9, Eligible 11 1 k := by
  refine ⟨by unfold Split; decide, by decide, ?_⟩
  intro k hk
  rw [List.mem_range'] at hk
  exact ⟨k,by omega,by omega,1,k,by unfold Split; simp;omega,by omega,by omega⟩
#print axioms Nine.A292684
#print axioms Nine.sharp
end Nine
