prelude
import Preserve
namespace Lac

-- Tiled substitutions, specified on the entire output tape.
structure Code (B : Word) where
  start : Starts B
  offset : Word
  atStart : ∀ i, offset (B i) = 0
  clean : ∀ w, Ternary w → ∀ n, Free w n →
    Free (fun u => (w (idx start u) + offset u) % 3) (n+1)

namespace Code
variable {B : Word} (c : Code B)

noncomputable def run (w : Word) : Word := fun u => (w (idx c.start u)+c.offset u)%3

theorem colors (w) : Ternary (c.run w) := fun _ => Nat.mod_lt _ (by decide)

theorem read {i u} (h : Cell B u i) (w) : c.run w u = (w i+c.offset u)%3 := by
  unfold run
  rw [c.start.unique (atIdx c.start u) h]

theorem startIdx (i) : idx c.start (B i) = i := by
  exact c.start.unique (atIdx c.start _) ⟨Nat.le_refl _,by have := c.start.grow i; omega⟩

theorem cellIdx {i u} (h : Cell B u i) : idx c.start u = i :=
  c.start.unique (atIdx c.start u) h

theorem origin : c.offset 0 = 0 := by
  have h := c.atStart 0
  rw [c.start.zero] at h
  exact h

end Code

theorem smallStarts {B : Word} (z : B 0 = 0) (width : ∀ i, Width (Len B i)) : Starts B := by
  refine ⟨z,?_⟩
  intro i
  have := width i
  unfold Width Len at this
  omega

noncomputable def single {B : Word} (z : B 0 = 0) (width : ∀ i, Width (Len B i)) : Code B := by
  let h := smallStarts z width
  let f := fun u => off (Len B (idx h u)) (u-B (idx h u))
  have loc : ∀ i j, j < Len B i → idx h (B i+j) = i := by
    intro i j hj
    apply h.unique (atIdx h _)
    unfold Cell; unfold Len at hj; omega
  refine ⟨h,f,?_,?_⟩
  · intro i
    have p := width i
    have e := loc i 0 (by unfold Width at p; omega)
    simp only [Nat.add_zero] at e
    unfold f
    rw [e,Nat.sub_self]
    exact (zeros p).1
  · intro w hw n hn
    apply Rows.next (w:=w) (B:=B) _ hn
    refine ⟨h,width,hw,?_⟩
    intro i j hj
    unfold f
    simp only [loc i j hj, Nat.add_sub_cancel_left,letter]

theorem single_at {B : Word} (z : B 0 = 0) (width : ∀ i, Width (Len B i)) (i j)
    (hj : j < Len B i) : (single z width).offset (B i+j) = off (Len B i) j := by
  let h := smallStarts z width
  have e : idx h (B i+j) = i := by
    apply h.unique (atIdx h _)
    unfold Cell; unfold Len at hj; omega
  change off (Len B (idx h (B i+j))) (B i+j-B (idx h (B i+j))) = _
  rw [e, Nat.add_sub_cancel_left]

noncomputable def join {B Q R : Word} (h : Starts B) (q : Code Q) (r : Code R)
    (link : ∀ i, R (Q i) = B i) : Code B := by
  let f := fun u => (q.offset (idx r.start u) + r.offset u)%3
  refine ⟨h,f,?_,?_⟩
  · intro i
    unfold f
    rw [← link,r.startIdx,q.atStart,r.atStart]
  · intro w hw n hn
    have e : (fun u => (w (idx h u)+f u)%3) = r.run (q.run w) := by
      funext u
      let k := idx r.start u
      let i := idx q.start k
      have a : Cell R u k := atIdx r.start u
      have b : Cell Q k i := atIdx q.start k
      have t := r.start.mono b.1
      have s : R (k+1) ≤ R (Q (i+1)) := r.start.mono b.2
      rw [link] at t s
      have p : idx h u = i := h.unique (atIdx h u) (by unfold Cell at a ⊢; omega)
      rw [p]
      change (w i + (q.offset k + r.offset u)%3)%3 = ((w i+q.offset k)%3+r.offset u)%3
      omega
    rw [e]
    exact r.clean _ (q.colors w) n ((q.clean _ hw n hn).smaller (by omega))

theorem join_at {B Q R : Word} (h : Starts B) (q : Code Q) (r : Code R)
    (link : ∀ i, R (Q i) = B i) (i u) (p : Cell R u (Q i)) :
    (join h q r link).offset u = r.offset u % 3 := by
  change (q.offset (idx r.start u)+r.offset u)%3 = _
  rw [r.cellIdx p,q.atStart,Nat.zero_add]

end Lac
