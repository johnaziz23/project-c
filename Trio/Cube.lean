prelude
import Init.Omega
import Init.Tactics
import Init.Data.Nat
import Init.Grind
import Init.GrindInstances

namespace Cube
set_option maxHeartbeats 3000000
def digits (n : Nat) : Nat :=
 if n=0 then 0 else digits (n/10) + n%10
termination_by n
decreasing_by omega

theorem zero : digits 0 = 0 := by rw [digits];simp

theorem step (n : Nat) : digits n = digits (n/10)+n%10 := by
 by_cases e : n=0
 · subst n; simp
 rw [digits,if_neg e]

theorem block (k a b : Nat) (hb : b < 10^k) :
    digits (a*10^k+b) = digits a + digits b := by
 induction k generalizing b with
 | zero =>
   have : b = 0 := by simpa using hb
   simp [this,zero]
 | succ k ih =>
   rw [Nat.pow_succ] at hb ⊢
   rw [← Nat.mul_assoc,step,show (a*10^k*10+b)/10=a*10^k+b/10 by omega,
       show (a*10^k*10+b)%10=b%10 by omega,ih _ (by omega),step b]
   omega

theorem comp (k a b : Nat) (h : a+b+1=10^k) : digits a+digits b=9*k := by
 induction k generalizing a b with
 | zero =>
   simp at h
   rw [show a=0 by omega,show b=0 by omega,zero]
 | succ k ih =>
   rw [Nat.pow_succ] at h
   have := ih (a/10) (b/10) (by omega)
   rw [step a, step b];omega

theorem chunk (l y z c : Nat) (hy : y=10^l) (hz : z+1=y)
    (hc : 1 ≤ c) (hl : 3*c<y) : digits (c*z^3)=18*l := by
 have h1 := comp l (c-1) (y-c) (by omega)
 have h2 := comp l (y-3*c) (3*c-1) (by omega)
 have e : c*z^3 = (((c-1)*y+(y-3*c))*y+(3*c-1))*y+(y-c) := by
   have a : c-1+1=c := by omega
   have b : y-c+c=y := by omega
   have d : y-3*c+3*c=y := by omega
   have f : 3*c-1+1=3*c := by omega
   grind
 rw [e,hy,block l _ _ (by omega),block l _ _ (by omega),block l _ _ (by omega)]
 rw [← hy]
 omega

/-- Quartic used to keep all thirteen coefficients of the cube positive. -/
def poly (x : Nat) := 3*x^4+3*x^3+3*x+3-x^2

theorem quart (x : Nat) (hx : x>0) :
    poly x+x^2=3*x^4+3*x^3+3*x+3 := by
 unfold poly
 have := Nat.pow_le_pow_right hx (by decide : 2 ≤ 3)
 omega

theorem expansion (x z : Nat) (hx : x>0) :
    (z*poly x)^3 = ((((((((((((27*z^3)*x+81*z^3)*x+54*z^3)*x+54*z^3)*x+225*z^3)*x+198*z^3)*x+53*z^3)*x+198*z^3)*x+225*z^3)*x+54*z^3)*x+54*z^3)*x+81*z^3)*x+27*z^3 := by
 have := quart x hx
 grind

theorem cubeSum (l y z x : Nat) (hy : y=10^l) (hz : z+1=y)
    (big : 1000 ≤ y) (hx : x=10^(23*l)) (wide : y^4 ≤ x) :
    digits ((z*poly x)^3) = 234*l := by
 have small (c : Nat) (hc : c≤225) : c*z^3 < 10^(23*l) := by
   have p : 0 < y^3 := Nat.pow_pos (by omega)
   have a := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (show z ≤ y by omega) 3)
   have b := Nat.mul_lt_mul_of_pos_right (show c<y by omega) p
   rw [Nat.pow_succ,Nat.mul_comm] at wide
   omega
 rw [expansion x z (by rw [hx]; exact Nat.pow_pos (by decide)),hx]

 rw [block (23*l) _ _ (small 27 (by decide))]
 rw [block (23*l) _ _ (small 81 (by decide))]
 rw [block (23*l) _ _ (small 54 (by decide))]
 rw [block (23*l) _ _ (small 54 (by decide))]
 rw [block (23*l) _ _ (small 225 (by decide))]
 rw [block (23*l) _ _ (small 198 (by decide))]
 rw [block (23*l) _ _ (small 53 (by decide))]
 rw [block (23*l) _ _ (small 198 (by decide))]
 rw [block (23*l) _ _ (small 225 (by decide))]
 rw [block (23*l) _ _ (small 54 (by decide))]
 rw [block (23*l) _ _ (small 54 (by decide))]
 rw [block (23*l) _ _ (small 81 (by decide))]
 rw [chunk l y z 27 hy hz (by decide) (by omega)]
 rw [chunk l y z 53 hy hz (by decide) (by omega)]
 rw [chunk l y z 54 hy hz (by decide) (by omega)]
 rw [chunk l y z 81 hy hz (by decide) (by omega)]
 rw [chunk l y z 198 hy hz (by decide) (by omega)]
 rw [chunk l y z 225 hy hz (by decide) (by omega)]
 omega

theorem tripleSum (l y z x : Nat) (hy : y=10^l) (hz : z+1=y)
    (big : 1000 ≤ y) (hx : x=10^(23*l)) (wide : 9*z<x) :
    digits (3*(z*poly x)) = 234*l := by
 have hx' : x>0 := by omega
 have h9 : digits (9*z) = 9*l := by
   have e : 9*z=8*10^l+(y-9) := by omega
   rw [e,block _ _ _ (by omega)]
   exact comp l _ _ (by omega)
 have h8 : digits (9*z-1) = 9*l-1 := by
   have e : 9*z-1=8*10^l+(y-10) := by omega
   rw [e,block _ _ _ (by omega)]
   have := comp l 9 (y-10) (by omega)
   rw [show digits 9=9 by rw [step];simp [zero]] at this
   rw [show digits 8=8 by rw [step];simp [zero]]
   omega
 have h3 : digits (3*z-1) = 9*l-1 := by
   have e : 3*z-1=2*10^l+(y-4) := by omega
   rw [e,block _ _ _ (by omega)]
   have := comp l 3 (y-4) (by omega)
   rw [show digits 3=3 by rw [step];simp [zero]] at this
   rw [show digits 2=2 by rw [step];simp [zero]]
   omega
 have hc := comp (23*l) (x-3*z) (3*z-1) (by omega)
 have e : 3*(z*poly x) = (((9*z*x+(9*z-1))*x+(x-3*z))*x+9*z)*x+9*z := by
   have := quart x hx'
   have a : 9*z-1+1=9*z := by omega
   have b : x-3*z+3*z=x := by omega
   grind
 rw [e,hx,block (23*l) _ _ (by omega),block (23*l) _ _ (by omega),
     block (23*l) _ _ (by omega),block (23*l) _ _ (by omega),← hx]
 omega

/-- No fixed upper bound on the solutions with nonzero last digit. -/
theorem A260906 (B : Nat) :
    ∃ n, B<n ∧ n%10=7 ∧ digits (3*n)=digits (n^3) := by
 let l := B+3
 let y := 10^l
 let z := y-1
 let x := 10^(23*l)
 have hy : y=10^l := rfl
 have hx : x=10^(23*l) := rfl
 have hl : 3≤l := by unfold l;omega
 have big : 1000 ≤ y := Nat.pow_le_pow_right (by decide : 0<10) hl
 have hz : z+1=y := by unfold z;omega
 have wide : y^4 ≤ x := by
   rw [hy,← Nat.pow_mul,hx]
   exact Nat.pow_le_pow_right (by decide) (by omega)
 have h2 : y*10 ≤ y^4 := by
   have a := Nat.mul_le_mul_left y (show 10≤y by omega)
   have b := Nat.pow_le_pow_right (show y>0 by omega) (by decide : 2≤4)
   rw [Nat.pow_two] at b
   omega
 have hq := quart x (by omega)
 have hm := Nat.pow_le_pow_right (show x>0 by omega) (by decide : 2≤3)
 refine ⟨z*poly x,?_,?_,?_⟩
 · have a := Nat.lt_two_pow_self (n:=l)
   have b := Nat.pow_le_pow_left (by decide : 2≤10) l
   have c := Nat.mul_le_mul_left z (show 1≤poly x by omega)
   have d : l=B+3 := rfl
   omega
 · have ends (k : Nat) (hk : 0<k) : 10^k%10=0 := by
     cases k with
     | zero => omega
     | succ k => rw [Nat.pow_succ,Nat.mul_mod_left]
   have dx : x%10=0 := ends (23*l) (by omega)
   have dy : y%10=0 := ends l (by omega)
   have a : z%10=9 := by omega
   have b : poly x%10=3 := by
     have h := congrArg (fun t : Nat => t%10) hq
     have e (j : Nat) : (x^(j+1))%10=0 := by
       rw [Nat.pow_succ,Nat.mul_mod,dx];simp
     have u : x^4%10=0 := e 3
     have v : x^3%10=0 := e 2
     have f : x^2%10=0 := e 1
     omega
   rw [Nat.mul_mod,a,b]
 · rw [tripleSum l y z x hy hz big hx (by omega),cubeSum l y z x hy hz big hx wide]

#print axioms Cube.A260906
end Cube
