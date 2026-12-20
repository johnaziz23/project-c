prelude
import Init.Omega
import Init.Tactics
import Init.Data.Nat
import Init.Grind
import Init.GrindInstances

namespace Prefix
def digits (n : Nat) : Nat :=
 if n=0 then 0 else digits (n/10) + n%10
termination_by n
decreasing_by omega

def total : Nat → Nat
 | 0 => 0
 | n+1 => total n + digits n

theorem appendDigit (n r : Nat) (hr : r<10) :
 digits (10*n+r) = digits n + r := by
 by_cases h : 10*n+r=0
 · have : r=0 := by omega
   have : n=0 := by omega
   simp [*]
 rw [digits, if_neg h,show (10*n+r)/10=n by omega,show (10*n+r)%10=r by omega]

theorem decade (n : Nat) : total (10*n) * 2 = 20*total n + 90*n := by
 induction n with
 | zero => rfl
 | succ n ih =>
   rw [Nat.mul_succ 10 n]
   have h (i : Nat) (hi : i≤10) :
       2*total (10*n+i) = 2*total (10*n)+2*i*digits n+i*(i-1) := by
     induction i with
     | zero => simp
     | succ i hi' =>
       rw [← Nat.add_assoc,total,appendDigit _ _ (by omega)]
       have := hi' (by omega)
       cases i <;> simp_all only [Nat.succ_sub_one] <;> grind
   have := h 10 (by decide)
   have ht : total (n+1) = total n + digits n := rfl
   omega

theorem formula (k : Nat) : total (100*k) = 100*(total k+9*k) := by
 have := decade k
 have h := decade (10*k)
 rw [← Nat.mul_assoc, show 10*10=100 by rfl] at h
 omega

theorem A316312 (k : Nat) : 100*k ∣ total (100*k) ↔ k ∣ total k := by
 rw [formula]
 constructor
 · rintro ⟨w, hw⟩
   exact ⟨w-9, by rw [Nat.mul_sub, Nat.mul_comm k 9]
                  rw [Nat.mul_assoc] at hw
                  omega⟩
 · rintro ⟨w, hw⟩
   exact ⟨w+9, by grind⟩
#print axioms Prefix.A316312
end Prefix
