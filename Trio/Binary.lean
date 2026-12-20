prelude
import Init.Omega
import Init.Tactics
import Init.Data.Nat

namespace Binary
set_option maxHeartbeats 1000000

/-- Hamming weight, by stripping the least significant binary digit. -/
def wt (n : Nat) : Nat :=
  if n = 0 then 0 else wt (n/2) + n%2
termination_by n
decreasing_by omega

def a : Nat → Nat
 | 0 => 0
 | n+1 => wt (a n) + wt (n+1)

theorem zero : wt 0 = 0 := by rw [wt];simp
theorem bit (n : Nat) : wt n = wt (n/2) + n%2 := by
 by_cases e : n = 0
 · subst n; simp
 · rw [wt];simp [e]

theorem basic (n : Nat) : wt n ≤ n ∧ (n > 0 → wt n > 0) ∧ wt (n+1) ≤ wt n + 1 := by
 induction n using Nat.strongRecOn with
 | ind n ih =>
   by_cases e : n=0
   · subst n; rw [bit 1,zero];decide
   have := ih (n/2) (by omega)
   rw [bit n,bit (n+1)]
   by_cases r : (n+1)/2 = n/2
   · rw [r];omega
   · rw [show (n+1)/2=n/2+1 by omega];omega

theorem sparse (n : Nat) (hn : n ≥ 4) (h : wt (n+1) = 1) : 3 ≤ wt n := by
 have p := (basic ((n+1)/2)).2.1 (by omega)
 have q := (basic (n/2/2)).2.1 (by omega)
 have r := (basic ((n+1)/2/2)).2.1 (by omega)
 rw [bit (n+1), bit ((n+1)/2)] at h
 rw [bit n,bit (n/2)]
 omega

theorem complement (k i : Nat) (h : i < 2^k) : wt (2^k-1-i) + wt i = k := by
 induction k generalizing i with
 | zero =>
   rw [Nat.pow_zero] at h
   have : i = 0 := by omega
   subst i; simp [zero]
 | succ k ih =>
   rw [Nat.pow_succ] at *
   rw [bit (2^k*2-1-i),bit i]
   rw [show (2^k*2-1-i)/2=2^k-1-i/2 by omega]
   have := ih (i/2) (by omega)
   omega

theorem power (k : Nat) : wt (2^k) = 1 := by
 induction k with
 | zero => rw [Nat.pow_zero,bit 1,zero]
 | succ k ih => rw [Nat.pow_succ,bit];simp [ih]

theorem enough (m : Nat) : 2*m ≤ 2^m := by
 induction m with
 | zero => decide
 | succ m ih =>
   rw [Nat.pow_succ]
   by_cases h : m=0
   · subst m;decide
   · omega

-- The index j has k-bit complement i = 2^k-1-j.
theorem control (m k : Nat) (hm : m ≥ 4) (mk : m ≤ k) (ke : k+m = 2^m+1)
    (j i : Nat) (h : j+i+1 = 2^k) (hi : i ≥ 4) :
    ∃ d, wt (a j)+d=m ∧ d ≤ wt i ∧ (wt i ≥ 2 → 0 < d) := by
 induction j generalizing i with
 | zero =>
   have hx := complement k i (by omega)
   rw [show 2^k-1-i=0 by omega,zero] at hx
   exact ⟨m,by rw [a,zero];omega,by omega,by omega⟩
 | succ j ih =>
   obtain ⟨d,ed,bd,pd⟩ := ih (i+1) (by omega) (by omega)
   have hc := complement k i (by omega)
   rw [show 2^k-1-i=j+1 by omega] at hc
   have wi := (basic i).2.1 (by omega)
   have wj := (basic (i+1)).2.1 (by omega)
   have upper := (basic i).2.2
   have forced : wt i ≤ 2 → d > 0 := by
     intro l
     apply pd
     by_cases b : wt (i+1)=1
     · have := sparse i hi b; omega
     · omega
   let z := d + wt i - 2
   have hz : z < 2^m := by unfold z;omega
   have ha : a (j+1) = 2^m-1-z := by rw [a];unfold z;omega
   refine ⟨wt z,by rw [ha];exact complement m z hz,?_,?_⟩
   · have := (basic (z/2)).1
     rw [bit z]
     unfold z at *
     omega
   · intro l
     apply (basic z).2.1
     unfold z
     omega

theorem advance (m k : Nat) (ke : k+m=2^m+1)
    (j i d : Nat) (h : j+i+2=2^k) (hd : wt (a j)+d=m) :
    a (j+1) + d + wt i = 2^m+1 := by
 have t := complement k i (by omega)
 rw [show 2^k-1-i=j+1 by omega] at t
 rw [a]; omega

theorem finish (t m k j : Nat) (ht : t ≥ 1) (mt : m=2^t+2)
    (ke : k+m=2^m+1) (hj : j+7=2^k) : a (j+7)=2 := by
 have hm : m ≥ 4 := by have := Nat.pow_le_pow_right (by decide : 2>0) ht;omega
 have p := enough m
 have mk : m ≤ k := by omega
 obtain ⟨d,hd,bd,pd⟩ := control m k hm mk ke j 6 (by omega) (by decide)
 have w6 : wt 6 = 2 := by decide +kernel
 rw [w6] at bd pd
 have e1 := advance m k ke j 5 d (by omega) hd
 rw [show wt 5 = 2 by decide +kernel] at e1
 have c := complement m d (by omega)
 have wd : wt d = 1 := by
   have : d=1 ∨ d=2 := by omega
   cases this with
   | inl he => rw [he]; decide +kernel
   | inr he => rw [he]; decide +kernel
 rw [show 2^m-1-d=a (j+1) by omega,wd] at c
 have e2 := advance m k ke (j+1) 4 1 (by omega) c
 rw [show wt 4=1 by decide +kernel] at e2; simp only [Nat.add_assoc,Nat.reduceAdd] at e2
 have w : wt (2^m-1)=m := by simpa [zero] using complement m 0 (by omega)
 have c2 : wt (a (j+2))+0=m := by rw [show a (j+2)=2^m-1 by omega,w]; rfl
 have e3 := advance m k ke (j+2) 3 0 (by omega) c2
 rw [show wt 3=2 by decide +kernel] at e3; simp only [Nat.add_assoc,Nat.reduceAdd] at e3
 have c3 : wt (a (j+3))+0=m := by rw [show a (j+3)=2^m-1 by omega,w]; rfl
 have e4 := advance m k ke (j+3) 2 0 (by omega) c3
 rw [show wt 2=1 by decide +kernel] at e4; simp only [Nat.add_assoc,Nat.reduceAdd] at e4
 have c4 : wt (a (j+4))+(m-1)=m := by rw [show a (j+4)=2^m by omega,power];omega
 have e5 := advance m k ke (j+4) 1 (m-1) (by omega) c4
 rw [show wt 1=1 by decide +kernel] at e5; simp only [Nat.add_assoc,Nat.reduceAdd] at e5
 have c5 := complement m (2^t) (by omega)
 rw [show 2^m-1-2^t = a (j+5) by omega,power] at c5
 have e6 := advance m k ke (j+5) 0 1 (by omega) c5
 rw [zero] at e6; simp only [Nat.add_assoc,Nat.reduceAdd] at e6
 change wt (a (j+6)) + wt (j+7) = 2
 rw [show a (j+6)=2^m by omega, hj,power,power]

theorem family (t : Nat) (ht : t ≥ 1) :
    let m := 2^t+2
    a (2^(2^m+1-m)) = 2 := by
 let m := 2^t+2
 let k := 2^m+1-m
 have p := enough m
 have hm : m ≥ 4 := by unfold m;have := Nat.pow_le_pow_right (by decide : 2>0) ht;omega
 have ke : k+m=2^m+1 := by unfold k;omega
 have q := enough k
 have e : 2^k-7+7=2^k := by omega
 have f := finish t m k (2^k-7) ht rfl ke e
 rw [e] at f
 exact f

theorem A392057 (B : Nat) : ∃ n, B<n ∧ a n=2 := by
 let t := B+1
 let m := 2^t+2
 let k := 2^m+1-m
 refine ⟨2^k,?_,family t (by unfold t;omega)⟩
 have := enough t
 have h := enough m
 have q := enough k
 have e : m = 2^t+2 := rfl
 have d : t = B+1 := rfl
 unfold k at *
 omega

#print axioms Binary.family
#print axioms Binary.A392057
end Binary
