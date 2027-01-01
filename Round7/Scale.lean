prelude
import Control

namespace Lac
def low (n : Nat) := 23^(n+40)
def high (n : Nat) := 26^(n+40)
def K := 2 * 23^40

theorem lo_step (n) : low (n+1) = low n * 23 := by
  unfold low
  rw [show n+1+40=n+40+1 by omega,Nat.pow_succ]

theorem hi_step (n) : high (n+1) = high n * 26 := by
  unfold high
  rw [show n+1+40=n+40+1 by omega,Nat.pow_succ]

theorem stretch (n : Nat) : n+100 ≤ low n ∧ 47*low n ≤ high n := by
  induction n with
  | zero => unfold low high; decide
  | succ n ih => rw [lo_step,hi_step]; omega

theorem positiveScale {s S : Nat} (hs : 0<s) (h : K*s ≤ S) :
    ∃ n, 2*(low n *s) ≤ S ∧ S < 46*(low n*s) := by
  apply Classical.byContradiction
  intro bad
  have all : ∀ n, 2*(low n*s) ≤ S := by
    intro n
    induction n with
    | zero => rw [← Nat.mul_assoc]; exact h
    | succ n ih =>
      have l : 46*(low n*s) ≤ S := Nat.le_of_not_lt (fun f => bad ⟨n,ih,f⟩)
      rw [lo_step,Nat.mul_assoc,Nat.mul_comm 23 s,← Nat.mul_assoc (low n) s 23]
      omega
  have p := (stretch S).1
  have q : low S ≤ low S*s := by
    simpa using Nat.mul_le_mul_left (low S) hs
  have := all S
  omega

theorem scale {s S : Nat} (hs : 0<s) (h : K*s ≤ S) :
    ∃ t : Nat, (23^(t+2)+23)*s ≤ S ∧ S + 23*s ≤ 26^(t+2)*s := by
  obtain ⟨n,a,b⟩ := positiveScale hs h
  refine ⟨n+38,?_⟩
  change (low n+23)*s ≤ S ∧ S + 23*s ≤ high n*s
  rw [Nat.add_mul]
  have p := stretch n
  have f := Nat.mul_le_mul_right s p.2
  rw [Nat.mul_assoc] at f
  have g := Nat.mul_le_mul_right s (show 23 ≤ low n by omega)
  omega

theorem big {s S : Nat} (_hs : 0<s) (h : K*s ≤ S) : 100*s ≤ S := by
  have k : 100 ≤ K := by unfold K; decide
  exact Nat.le_trans (Nat.mul_le_mul_right _ k) h

structure View (s : Nat) where
  pos : 0 < s
  read : Word
  color : Word
  zero : read 0 = 0
  blank : color 0 = 0
  near : ∀ n, read n*s ≤ n+2*s ∧ n ≤ read n*s+2*s

namespace View
variable {s S : Nat} (v : View s)
def start (S : Nat) (i : Nat) := v.read (i*S) - 16

theorem position (S i) :
    v.start S i*s ≤ i*S+2*s ∧ i*S ≤ v.start S i*s+18*s := by
  have e := v.near (i*S)
  unfold start
  rw [Nat.sub_mul]
  omega

theorem intervals (h : K*s ≤ S) :
    ∃ t : Nat, ∀ i, 23^(t+2)+3 ≤ Len (v.start S) i ∧ Len (v.start S) i+3 ≤ 26^(t+2) := by
  obtain ⟨t,l,r⟩ := scale v.pos h
  refine ⟨t,?_⟩
  intro i
  have p := v.position S i
  have q := v.position S (i+1)
  rw [Nat.add_mul i 1 S,Nat.one_mul] at q
  generalize 23^(t+2) = a at *
  generalize 26^(t+2) = b at *
  rw [Nat.add_mul] at l
  unfold Len
  constructor
  · apply Nat.le_of_mul_le_mul_right _ v.pos
    rw [Nat.add_mul,Nat.sub_mul]
    omega
  · apply Nat.le_of_mul_le_mul_right _ v.pos
    rw [Nat.add_mul,Nat.sub_mul]
    omega

theorem points (h : K*s ≤ S) : Starts (v.start S) := by
  have p := big v.pos h
  refine ⟨by simp [start,v.zero],?_⟩
  intro i
  have u := v.position S i
  have w := v.position S (i+1)
  rw [Nat.add_mul i 1 S,Nat.one_mul] at w
  apply Nat.le_of_mul_le_mul_right _ v.pos
  rw [Nat.add_mul]
  omega

theorem mark (h : K*s ≤ S) {j : Nat} (hj : 0 < j) :
    v.read (j*S) = v.start S j+16 := by
  have p := big v.pos h
  have q : S ≤ j*S := by simpa using Nat.mul_le_mul_right S hj
  have e := v.near (j*S)
  have u : 16 ≤ v.read (j*S) := by
    apply Nat.le_of_mul_le_mul_right _ v.pos
    omega
  unfold start; omega
end View
end Lac
