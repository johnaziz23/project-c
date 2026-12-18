import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

namespace ProjectC.Chung

def F (m : ℕ) := Nat.fib (2*m)

/-- Greedy digit sum using F_{2m}, F_{2m-2}, ... , F_2, in that order. -/
def ds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m+1, n => n / F (m+1) + ds m (n % F (m+1))

lemma pos {j : ℕ} (hj : 1 ≤ j) : 0 < F j := Nat.fib_pos.mpr (by omega)
lemma large {j : ℕ} (hj : 2 ≤ j) : 3 ≤ F j :=
  (show 3 ≤ Nat.fib 4 by decide).trans (Nat.fib_mono (by omega))
lemma room {j : ℕ} (hj : 3 ≤ j) : 8 ≤ F j :=
  (show 8 ≤ Nat.fib 6 by decide).trans (Nat.fib_mono (by omega))

lemma block (m q r : ℕ) (h : r < F (m+1)) :
    ds (m+1) (F (m+1)*q+r) = q + ds m r := by
  rw [ds,add_comm (F (m+1)*q),Nat.add_mul_div_left _ _ (pos (by omega)),
    Nat.add_mul_mod_self_left,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h,zero_add]

lemma small (m r : ℕ) (h : r < F (m+1)) : ds (m+1) r = ds m r := by
  simpa using block m 0 r h

lemma head (m : ℕ) (hm : 2 ≤ m) :
    ds m 1 = 1 ∧ ds m 2 = 2 ∧ ds m 3 = 1 := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h := room (j := m+1) (by omega)
    rw [small m 1 (by omega),small m 2 (by omega),small m 3 (by omega)]
    exact ih

lemma split (m : ℕ) :
    F (m+2) = F (m+1)*2 + Nat.fib (2*m+1) := by
  unfold F
  rw [show 2*(m+2) = 2*(m+1)+2 by omega,Nat.fib_add_two,
    show 2*(m+1)+1 = 2*m+1+2 by omega,Nat.fib_add_two (n := 2*m+1)]
  rw [show 2*m+1+1 = 2*(m+1) by omega]
  omega

lemma oddTail (m : ℕ) (hm : 2 ≤ m) (d : ℕ) (hd : 1 ≤ d) (hd' : d ≤ 3) :
    ds m (Nat.fib (2*m+1)-d) = if d = 2 then m-1 else m := by
  induction m, hm using Nat.le_induction with
  | base => interval_cases d <;> decide
  | succ m hm ih =>
    have a : 3 ≤ Nat.fib (2*m+1) :=
      (show 3 ≤ Nat.fib 4 by decide).trans (Nat.fib_mono (by omega))
    have b : Nat.fib (2*m+1) ≤ F (m+1) := Nat.fib_mono (by omega)
    have e : Nat.fib (2*(m+1)+1) = Nat.fib (2*m+1) + F (m+1) := by
      rw [show 2*(m+1)+1 = 2*m+1+2 by omega,Nat.fib_add_two]
      unfold F
      rw [show 2*m+1+1 = 2*(m+1) by omega]
    rw [show Nat.fib (2*(m+1)+1)-d = F (m+1)*1+(Nat.fib (2*m+1)-d) by omega,
      block _ _ _ (by omega),ih]
    split <;> omega

lemma tail (m : ℕ) (hm : 2 ≤ m) (d : ℕ) (hd : 1 ≤ d) (hd' : d ≤ 3) :
    ds m (F (m+1)-d) = if d = 2 then m else m+1 := by
  cases m with
  | zero => omega
  | succ m =>
    by_cases h : m = 1
    · subst m; interval_cases d <;> decide
    have a : 3 ≤ Nat.fib (2*m+1) :=
      (show 3 ≤ Nat.fib 4 by decide).trans (Nat.fib_mono (by omega))
    have b : Nat.fib (2*m+1) ≤ F (m+1) := Nat.fib_mono (by omega)
    rw [show F (m+1+1)-d = F (m+1)*2+(Nat.fib (2*m+1)-d) by
          rw [show m+1+1 = m+2 by omega, split m]; omega,block _ _ _ (by omega),oddTail m (by omega) d hd hd']
    split <;> omega

lemma close_pair {a x : ℕ} (l : a ∣ x) (r : a ∣ x+2) : a ≤ 2 :=
  Nat.le_of_dvd (by decide : 0 < 2) ((Nat.dvd_add_iff_right l).mpr r)

/-- Across a boundary, the last three entries on the left have equal
outer weights. With fewer than three entries on the left, use the right. -/
lemma cross (m A b x : ℕ) (hm : 2 ≤ m) (hz : b = 0 → A = 0)
    (lo : x < F (m+1)) (hi : F (m+1) ≤ x+5)
    (good : ∀ j, x ≤ j → j ≤ x+5 → b + ds (m+1) j ∣ A+j) : False := by
  have big := room (j := m+1) (by omega)
  by_cases left : x+3 ≤ F (m+1)
  · have h := good (F (m+1)-3) (by omega) (by omega)
    have g := good (F (m+1)-1) (by omega) (by omega)
    rw [small _ _ (by omega),tail _ hm _ (by decide) (by decide),if_neg (by decide)] at h g
    rw [show A+(F (m+1)-1) = A+(F (m+1)-3)+2 by omega] at g
    have := close_pair h g
    omega
  obtain ⟨h₁,h₂,h₃⟩ := head m hm
  have right (i : ℕ) (h : i ≤ 4) (p : F (m+1)+i ≤ x+5) :
      b + (1 + ds m i) ∣ A+(F (m+1)+i) := by
    have w := good (F (m+1)*1+i) (by omega) (by omega)
    rw [block _ _ _ (by omega),mul_one] at w
    exact w
  have a := right 1 (by decide) (by omega)
  have c := right 3 (by decide) (by omega)
  rw [h₁] at a
  rw [h₃,show A+(F (m+1)+3) = A+(F (m+1)+1)+2 by omega] at c
  have := close_pair a c
  have zb : b = 0 := by omega
  have za := hz zb
  subst b A
  have e := right 2 (by decide) (by omega)
  rw [h₂] at e
  change 3 ∣ 0+(F (m+1)+2) at e
  change 2 ∣ 0+(F (m+1)+1) at a
  by_cases last : x+1 = F (m+1)
  · have f := right 4 (by decide) (by omega)
    have d : ds m 4 = 2 := by
      clear * - hm
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ m hm ih =>
        have := room (j := m+1) (by omega)
        rw [small _ _ (by omega),ih]
    rw [d,show 0+(F (m+1)+4) = 0+(F (m+1)+2)+2 by omega] at f
    have t : 3 ≤ 2 := close_pair e f
    omega
  have w := good (F (m+1)-2) (by omega) (by omega)
  rw [small _ _ (by omega),tail _ hm _ (by decide) (by decide),if_pos rfl,zero_add,zero_add] at w
  have odd : ¬2 ∣ m := fun d => by have := d.trans w; omega
  have four : 4 ∣ 2*(m+1) := by omega
  have t : 3 ∣ F (m+1) := Nat.fib_dvd 4 _ four
  omega

lemma no_window (m : ℕ) (hm : 2 ≤ m) (A b x : ℕ) (hz : b = 0 → A = 0)
    (bound : x+5 < F (m+1))
    (good : ∀ j, x ≤ j → j ≤ x+5 → b + ds m j ∣ A+j) : False := by
  induction m, hm using Nat.le_induction generalizing A b x with
  | base =>
    change x+5 < 8 at bound
    have h := good 2 (by omega) (by omega)
    have g := good 4 (by omega) (by omega)
    change b+2 ∣ A+2 at h
    change b+2 ∣ A+2+2 at g
    have := close_pair h g
    have z : b = 0 := by omega
    have e := good 5 (by omega) (by omega)
    change b+3 ∣ A+5 at e
    rw [hz z,z] at e
    exact (by decide : ¬ 0+3 ∣ 0+5) e
  | succ m hm ih =>
    let B := F (m+1)
    have big : 8 ≤ B := room (by omega)
    have upper : x+5 < B*3 := by
      have u : Nat.fib (2*m+1) ≤ B := Nat.fib_mono (by omega)
      rw [show m+1+1 = m+2 by omega,split] at bound
      unfold B at *
      omega
    let q := x / B
    let t := x % B
    have low : t < B := Nat.mod_lt _ (by omega)
    have eq : B*q+t = x := Nat.div_add_mod _ _
    clear_value q t
    have smallq : q ≤ 2 := by
      by_contra! h
      have := Nat.mul_le_mul_left B h
      omega
    have hz' : b+q = 0 → A+B*q = 0 := by
      intro e
      rw [hz (by omega), show q = 0 by omega,mul_zero,zero_add]
    by_cases inside : t+5 < B
    · apply ih (A+B*q) (b+q) t hz' inside
      intro j hj hj'
      have r := good (B*q+j) (by omega) (by omega)
      rw [block m q j (by change j < B; omega), ← add_assoc, ← add_assoc] at r
      exact r
    have pq : q ≤ 1 := by
      by_contra! h
      rw [show q = 2 by omega] at eq
      omega
    by_cases z : q = 0
    · rw [z,mul_zero,zero_add] at eq
      subst x
      exact cross m A b t hm hz low (by change B ≤ t+5; omega) good
    have e : q = 1 := by omega
    rw [e,mul_one] at eq
    apply cross m (A+B) (b+1) t hm (by omega) low (by change B ≤ t+5; omega)
    intro j hj hj'
    have r := good (B+j) (by omega) (by omega)
    have id : ds (m+1) (B+j) = 1 + ds (m+1) j := by
      by_cases h : j < B
      · simpa only [mul_one,small m j h] using block m 1 j h
      have h1 := block m 1 (j-B) (by change j-B < B; omega)
      have h2 := block m 2 (j-B) (by change j-B < B; omega)
      change ds (m+1) (B*1+(j-B)) = _ at h1
      change ds (m+1) (B*2+(j-B)) = _ at h2
      rw [show B*1+(j-B) = j by omega] at h1
      rw [show B*2+(j-B) = B+j by omega] at h2
      omega
    rw [id,← add_assoc,← add_assoc] at r
    exact r

/-- Starting with n places includes every nonzero digit of n. -/
def digitSum (n : ℕ) := ds n n

lemma stable (m n : ℕ) (h : n < F (m+1)) : ds m n = digitSum n := by
  have mono (a b : ℕ) (ha : n < F (a+1)) (hab : a ≤ b) : ds b n = ds a n := by
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ b hb ih =>
      rw [small b n (ha.trans_le (Nat.fib_mono (by omega))),ih]
  unfold digitSum
  rcases le_total m n with le|le
  · exact (mono m n h le).symm
  · apply mono n m _ le
    have := Nat.le_fib_add_one (n := 2*(n+1))
    unfold F
    omega

/-- OEIS A381585. No six consecutive positive integers all belong to A381581. -/
theorem A381585 (x : ℕ) : ∃ j : ℕ, x ≤ j ∧ j ≤ x+5 ∧ ¬digitSum j ∣ j := by
  by_contra! h
  have size : x+5 < F (x+5+1) := by
    unfold F
    have := Nat.le_fib_self (n := 2*(x+5+1)) (by omega)
    omega
  apply no_window (x+5) (by omega) 0 0 x (by simp) size
  intro j l u
  rw [zero_add,zero_add,stable _ _ (u.trans_lt size)]
  exact h j l u

/-- The five-term example recorded by Eldar certifies sharpness. -/
theorem five (i : ℕ) (hi : i < 5) :
    digitSum (57744971+i) ∣ 57744971+i := by
  have h : 57744971+i < F (19+1) := by
    have e : F (19+1) = 102334155 := by decide +kernel
    omega
  rw [← stable _ _ h]
  interval_cases i <;> decide +kernel

#print axioms five
#print axioms A381585
end ProjectC.Chung
