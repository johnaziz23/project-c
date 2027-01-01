prelude
import Scale
namespace Lac

structure Step {s : Nat} (v : View s) (S : Nat) where
  large : K*s ≤ S
  code : Code (v.start S)
  correct : ∀ j, idx code.start (v.read (j*S)) = j ∧
    (code.offset (v.read (j*S)) + v.color (j*S))%3 = 0

theorem makeStep {s S} (v : View s) (h : K*s ≤ S) : Nonempty (Step v S) := by
  obtain ⟨t,hB⟩ := v.intervals h
  let c := fun j => (3 - v.color (j*S)%3)%3
  obtain ⟨x,hx⟩ := control (v.points h) t hB c (fun _ => Nat.mod_lt _ (by decide))
  refine ⟨⟨h,x,?_⟩⟩
  intro j
  by_cases hj : j=0
  · subst j
    rw [Nat.zero_mul,v.zero,v.blank,x.origin]
    have e := x.startIdx 0
    rw [x.start.zero] at e
    exact ⟨e,rfl⟩
  · have f : 16 < Len (v.start S) j := by
      have z := Nat.le_trans (powers (t+1)).1 (Nat.le_add_right (23^(t+2)) 3)
      exact Nat.lt_of_lt_of_le (by decide : 16 < 23) (Nat.le_trans z (hB j).1)
    rw [v.mark h (by omega : 0<j),hx]
    refine ⟨x.cellIdx ?_,?_⟩
    · unfold Cell
      unfold Len at f
      clear hB
      omega
    · unfold c
      clear hB
      omega

namespace Step
variable {s S : Nat} {v : View s} (d : Step v S)

noncomputable def next : View S where
  pos := by have := big v.pos d.large; have := v.pos; omega
  read := fun n => idx d.code.start (v.read n)
  color := fun n => (d.code.offset (v.read n) + v.color n)%3
  zero := by simpa only [Nat.zero_mul] using (d.correct 0).1
  blank := by simpa only [Nat.zero_mul] using (d.correct 0).2
  near := by
    intro n
    let j := idx d.code.start (v.read n)
    have a := atIdx d.code.start (v.read n)
    have x := Nat.mul_le_mul_right s a.1
    have y := Nat.mul_le_mul_right s (Nat.le_of_lt a.2)
    have p := v.position S j
    have q := v.position S (j+1)
    rw [Nat.add_mul j 1 S,Nat.one_mul] at q
    have g := big v.pos d.large
    have e := v.near n
    unfold j at p q
    omega

theorem exactRead (j : Nat) : d.next.read (j*S) = j ∧ d.next.color (j*S) = 0 :=
  d.correct j

end Step

structure Scales (p : Word) : Prop where
  first : p 0 = 1
  gap : ∀ i, K*p i ≤ p (i+1)

namespace Scales
variable {p : Word} (h : Scales p)

def base : View 1 where
  pos := by decide
  read := fun n => n
  color := fun _ => 0
  zero := rfl
  blank := rfl
  near := by intro n; simp

noncomputable def level : (i : Nat) → View (p i)
  | 0 => h.first.symm ▸ base
  | i+1 => (Classical.choice (makeStep (level i) (h.gap i))).next

noncomputable def step (i : Nat) : Step (h.level i) (p (i+1)) :=
  Classical.choice (makeStep (h.level i) (h.gap i))

theorem link (i) : h.level (i+1) = (h.step i).next := by rw [level]; rfl

theorem root (n : Nat) :
    (h.level 0).read n = n ∧ (h.level 0).color n = 0 := by
  rw [level]
  have aux (a : Nat) (e : a = 1) :
      (e.symm ▸ base : View a).read n = n ∧ (e.symm ▸ base : View a).color n = 0 := by
    subst a
    exact ⟨rfl,rfl⟩
  exact aux _ h.first

theorem exactRead (i j : Nat) :
    (h.level i).read (j*p i) = j ∧ (h.level i).color (j*p i) = 0 := by
  cases i with
  | zero => rw [show j*p 0=j by rw [h.first,Nat.mul_one]]; exact h.root j
  | succ i => rw [h.link]; exact (h.step i).exactRead j

end Scales
end Lac
