prelude
import Step
namespace Lac

def SquareFree (w : Word) : Prop :=
  ∀ s d, 0 < d → ¬ (∀ j, j < d → w (s+j) = w (s+d+j))

def sample (w : Word) (p : Nat) : Word := fun j => w (j*p)

namespace Scales
variable {p : Word} (h : Scales p)

-- Each noninitial position reads a strictly smaller index in the next tape.
theorem descend (i n : Nat) : idx (h.step i).code.start (n+1) < n+1 := by
  have r := atIdx (h.step i).code.start (n+1)
  have a := (h.step i).code.start.bound (idx (h.step i).code.start (n+1))
  have := r.1
  omega

noncomputable def word (i n : Nat) : Nat :=
  match n with
  | 0 => 0
  | j+1 => (word (i+1) (idx (h.step i).code.start (j+1)) + (h.step i).code.offset (j+1))%3
termination_by n
decreasing_by exact h.descend i j

theorem ternary (i) : Ternary (h.word i) := by
  intro n
  cases n <;> rw [word]
  · decide
  · exact Nat.mod_lt _ (by decide)

theorem agrees (i) : h.word i = (h.step i).code.run (h.word (i+1)) := by
  funext n
  cases n with
  | zero =>
    have z := (h.step i).code.startIdx 0
    rw [(h.step i).code.start.zero] at z
    rw [word,Code.run,z,word,(h.step i).code.origin]
  | succ j => rw [word]; rfl

theorem allFree (n : Nat) (i : Nat) : Free (h.word i) n := by
  induction n generalizing i with
  | zero => intro s d hd hn; omega
  | succ n ih =>
    rw [h.agrees]
    exact (h.step i).code.clean _ (h.ternary (i+1)) n (ih (i+1))

theorem reflect (n i : Nat) :
    h.word 0 n = (h.word i ((h.level i).read n) + (h.level i).color n)%3 := by
  induction i with
  | zero =>
    rw [(h.root n).1,(h.root n).2,Nat.add_zero,Nat.mod_eq_of_lt (h.ternary 0 n)]
  | succ i ih =>
    rw [h.link]
    conv => lhs; rw [ih,h.agrees i]
    let u := (h.level i).read n
    let j := idx (h.step i).code.start u
    let a := h.word (i+1) j
    let b := (h.step i).code.offset u
    let c := (h.level i).color n
    change ((a+b)%3+c)%3 = (a+(b+c)%3)%3
    omega

theorem sample_eq (i : Nat) : sample (h.word 0) (p i) = h.word i := by
  funext j
  unfold sample
  rw [h.reflect (j*p i) i,(h.exactRead i j).1,(h.exactRead i j).2,
    Nat.add_zero,Nat.mod_eq_of_lt (h.ternary i j)]

theorem free (i) : SquareFree (h.word i) :=
  fun s d hd => h.allFree (s+d+d) i s d hd (Nat.le_refl _)

end Scales

theorem lacunary (p : Word) (first : p 0 = 1) (gap : ∀ i, K*p i ≤ p (i+1)) :
    ∃ w, Ternary w ∧ SquareFree w ∧ ∀ i, SquareFree (sample w (p i)) := by
  have h : Scales p := ⟨first,gap⟩
  exact ⟨h.word 0,h.ternary 0,h.free 0,fun i => by rw [h.sample_eq]; exact h.free i⟩

-- Question 33, strengthened: no coprimality hypothesis.
theorem question33 :
    ∃ p k : Nat, 0 < p ∧ 0 < k ∧ ∀ a : Nat → Nat,
      a 0 = p → (∀ i, k*a i < a (i+1)) →
      ∃ w : Nat → Nat, (∀ j, w j < 3) ∧ SquareFree w ∧
        ∀ i, SquareFree (fun j => w (j*a i)) := by
  have pos : 0 < K := by unfold K; decide
  refine ⟨K,K,pos,pos,?_⟩
  intro a first gap
  let s : Word := fun i => match i with | 0 => 1 | j+1 => a j
  have g : ∀ i, K*s i ≤ s (i+1) := by
    intro i
    cases i with
    | zero => change K*1 ≤ a 0; rw [Nat.mul_one,first]; exact Nat.le_refl _
    | succ i => exact Nat.le_of_lt (gap i)
  obtain ⟨w,c,f,h⟩ := lacunary s rfl g
  exact ⟨w,c,f,fun i => h (i+1)⟩

#print axioms Rows.next
#print axioms control
#print axioms lacunary
#print axioms question33
end Lac
