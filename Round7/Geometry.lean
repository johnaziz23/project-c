prelude
import Tape
namespace Lac

def Ternary (w : Word) := ∀ i, w i < 3

def Free (w : Word) (n : Nat) : Prop :=
  ∀ s d, 0 < d → s+d+d ≤ n → (∀ i, i < d → w (s+i) = w (s+d+i)) → False

theorem Free.smaller {w n m} (h : Free w n) (k : m ≤ n) : Free w m :=
  fun s d hd hn => h s d hd (by omega)

theorem Free.adj {w n} (h : Free w n) {i} (k : i+2 ≤ n) : w i ≠ w (i+1) := by
  intro e
  apply h i 1 (by omega) k
  intro j hj
  rw [show j = 0 by omega]
  exact e

structure Starts (B : Word) : Prop where
  zero : B 0 = 0
  grow : ∀ i, B i + 2 ≤ B (i+1)

def Len (B : Word) (i : Nat) := B (i+1)-B i
def Cell (B : Word) (u i : Nat) : Prop := B i ≤ u ∧ u < B (i+1)
def Edge (B : Word) (u i : Nat) : Prop := u ≤ B i ∧ ∀ j, j < i → B j < u

namespace Starts
variable {B : Word} (h : Starts B)
include h

theorem dist {i j} (ij : i ≤ j) : B i + 2*(j-i) ≤ B j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i; omega
  | succ j ih =>
    by_cases e : i = j+1
    · subst i; omega
    · have := h.grow j
      have := ih (by omega)
      omega

theorem bound (j) : 2*j ≤ B j := by
  have := h.dist (i:=0) (j:=j) (by omega)
  omega

theorem mono {i j} (e : i ≤ j) : B i ≤ B j := by
  have := h.dist e; omega

theorem strict {i j} (e : i < j) : B i < B j := by
  have := h.dist (Nat.le_of_lt e); omega

theorem reflect {i j} (e : B i < B j) : i < j := by
  apply Classical.byContradiction
  intro no
  have := h.mono (i:=j) (j:=i) (by omega)
  omega

theorem plus (i) : B i + Len B i = B (i+1) := by
  have := h.grow i; unfold Len; omega

theorem cell (u : Nat) : ∃ i, Cell B u i := by
  induction u with
  | zero => exact ⟨0,by have := h.zero; have := h.grow 0; unfold Cell; omega⟩
  | succ u ih =>
    obtain ⟨i,a,b⟩ := ih
    by_cases e : u+1 < B (i+1)
    · exact ⟨i,by omega,e⟩
    · have := h.grow (i+1)
      exact ⟨i+1,by omega,by omega⟩

theorem edge (u : Nat) : ∃ i, Edge B u i := by
  obtain ⟨i,a,b⟩ := h.cell u
  by_cases e : B i = u
  · exact ⟨i,by omega, fun j hj => by have := h.strict hj; omega⟩
  · exact ⟨i+1,by omega,fun j hj => by have := h.mono (i:=j) (j:=i) (by omega); omega⟩

theorem unique {i j u} (f : Cell B u i) (g : Cell B u j) : i = j := by
  have a := h.reflect (Nat.lt_of_le_of_lt f.1 g.2)
  have b := h.reflect (Nat.lt_of_le_of_lt g.1 f.2)
  omega

theorem subcell {i j u v} (f : Cell B u i) (g : Cell B v j) (e : u ≤ v) : i ≤ j := by
  have := h.reflect (i:=i) (j:=j+1) (by unfold Cell at f g; omega)
  omega

end Starts

noncomputable def idx {B : Word} (h : Starts B) (u : Nat) := Classical.choose (h.cell u)
theorem atIdx {B} (h : Starts B) (u : Nat) : Cell B u (idx h u) :=
  Classical.choose_spec (h.cell u)

def ExactRow (B w v : Word) :=
  ∀ i j, j < Len B i → v (B i+j) = letter (Len B i) (w i) j

structure Rows (B w v : Word) extends Starts B where
  width : ∀ i, Width (Len B i)
  alph : Ternary w
  spelling : ExactRow B w v

namespace Rows
variable {B w v : Word} (r : Rows B w v)
include r

theorem first (i) : v (B i) = w i := by
  have h := r.width i
  have p := r.spelling i 0 (by unfold Width at h; omega)
  rw [Nat.add_zero,letter,(zeros h).1,Nat.add_zero,Nat.mod_eq_of_lt (r.alph i)] at p
  exact p

theorem threeRows (i t) (h : B i+t < B (i+3)) :
    v (B i+t) = three (Len B i) (Len B (i+1)) (Len B (i+2))
      (w i) (w (i+1)) (w (i+2)) t := by
  have a := r.plus i
  have b : B (i+1) + Len B (i+1) = B (i+2) := r.plus (i+1)
  have c : B (i+2) + Len B (i+2) = B (i+3) := r.plus (i+2)
  unfold three
  split
  · exact r.spelling i _ (by omega)
  · split
    · rw [←r.spelling (i+1) _ (by omega),show B (i+1)+(t-Len B i) = B i+t by omega]
    · rw [←r.spelling (i+2) _ (by omega),
          show B (i+2)+(t-(Len B i+Len B (i+1))) = B i+t by omega]

theorem localNo {i s d} (f : Cell B s i) (hd : 0 < d) (last : s+d+d ≤ B (i+3))
    (xy : w i ≠ w (i+1)) (yz : w (i+1) ≠ w (i+2))
    (sq : ∀ j, j < d → v (s+j) = v (s+d+j)) : False := by
  have a := r.plus i
  have b : B (i+1) + Len B (i+1) = B (i+2) := r.plus (i+1)
  have c : B (i+2) + Len B (i+2) = B (i+3) := r.plus (i+2)
  unfold Cell at f
  apply localFree (i:=s-B i) (r.width i) (r.width (i+1)) (r.width (i+2))
    (r.alph i) (r.alph (i+1)) (r.alph (i+2)) xy yz (by omega) hd (by omega)
  intro j hj
  rw [←r.threeRows i _ (by omega),←r.threeRows i _ (by omega)]
  rw [show B i+(s-B i+j) = s+j by omega, show B i+(s-B i+d+j) = s+d+j by omega]
  exact sq j hj

theorem align {u i k} (f : Cell B u i) (xy : w i ≠ w (i+1))
    (eq : ∀ j, j < Len B k → v (u+j) = v (B k+j)) :
    u = B i ∧ Len B k = Len B i := by
  have a := r.plus i
  have b : B (i+1) + Len B (i+1) = B (i+2) := r.plus (i+1)
  have c : B (i+2) + Len B (i+2) = B (i+3) := r.plus (i+2)
  have g := r.grow (i+2)
  unfold Cell at f
  have z : u-B i = 0 ∧ Len B k = Len B i := by
    apply synced (z:=w k) (r.width i) (r.width (i+1)) (r.width k)
      (r.alph i) (r.alph (i+1)) xy (by omega)
    intro j hj t
    have e := eq j hj
    rw [r.spelling k j hj,show u+j = B i+(u-B i+j) by omega,
        r.threeRows i _ (by omega)] at e
    unfold three at e ⊢
    rw [if_pos t] at e ⊢
    exact e
  exact ⟨by omega,z.2⟩
end Rows
end Lac
