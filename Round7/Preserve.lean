prelude
import Geometry
namespace Lac
namespace Rows
variable {B w v : Word} (r : Rows B w v)
include r

theorem room {n i} (hn : 3 ≤ n) (hi : B i < n+1) : i+2 ≤ n := by
  have h := r.bound i
  omega

theorem travel {n s m d i k}
    (hn : 3 ≤ n) (free : Free w n) (last : m+d ≤ n+1)
    (eq : ∀ q, q < d → v (s+q) = v (m+q))
    (le : s ≤ B i) (full : B (i+1) ≤ s+d)
    (p : Cell B (m+(B i-s)) k) :
    m+(B i-s) = B k ∧ Len B i = Len B k := by
  have a := r.plus i
  have b := r.grow i
  have z : B k < n+1 := by unfold Cell at p; omega
  apply r.align p (free.adj (r.room hn z))
  intro j hj
  have e := eq (B i-s+j) (by omega)
  rw [show s+(B i-s+j)=B i+j by omega, ←Nat.add_assoc] at e
  exact e.symm

theorem carry {n s m d i j}
    (hn : 3 ≤ n) (free : Free w n) (last : m+d ≤ n+1)
    (eq : ∀ q, q < d → v (s+q) = v (m+q))
    (a : Edge B s i) (b : Edge B m j) (full : B (i+1) ≤ s+d) :
    B (j+1) ≤ m+d ∧ B j-m ≤ B i-s := by
  obtain ⟨k,p⟩ := r.cell (m+(B i-s))
  obtain ⟨u,l⟩ := r.travel hn free last eq a.1 full p
  have hj : j ≤ k := by
    apply Classical.byContradiction
    intro no
    have := b.2 k (by omega)
    omega
  have h := r.mono hj
  have h' : B (j+1) ≤ B (k+1) := r.mono (Nat.succ_le_succ hj)
  have f := r.plus k
  have g := r.plus i
  have := a.1
  omega

theorem copy {n s d i j}
    (hn : 3 ≤ n) (free : Free w n) (last : s+d+d ≤ n+1)
    (eq : ∀ q, q < d → v (s+q) = v (s+d+q))
    (a : Edge B s i) (b : Edge B (s+d) j) (aligned : B i+d=B j)
    (q : Nat) (hq : i+q < j) : B (i+q)+d=B (j+q) ∧ w (i+q)=w (j+q) := by
  have pos := b.2 (i+q) hq
  have low := r.mono (i:=i) (j:=i+q) (by omega)
  have start := a.1
  have hit : B (i+q)+d=B (j+q) := by
    induction q with
    | zero => exact aligned
    | succ q ih =>
      have h : i+q < j := by omega
      have left := r.mono (i:=i) (j:=i+q) (by omega)
      have k := ih h (b.2 (i+q) h) left
      have cell : Cell B (s+d+(B (i+q)-s)) (j+q) := by
        have := r.grow (j+q)
        unfold Cell; omega
      have full : B (i+q+1) ≤ s+d := Nat.le_of_lt pos
      have len := (r.travel hn free last eq (by omega : s ≤ B (i+q)) full cell).2
      have u := r.plus (i+q)
      have v' := r.plus (j+q)
      change B (i+q+1)+d=B (j+q+1)
      omega
  refine ⟨hit,?_⟩
  have k := eq (B (i+q)-s) (by omega)
  rw [show s+(B (i+q)-s) = B (i+q) by omega,
      show s+d+(B (i+q)-s) = B (j+q) by omega, r.first,r.first] at k
  exact k

theorem noSquare {n s d}
    (hn : 3 ≤ n) (free : Free w n) (hd : 0 < d) (last : s+d+d ≤ n+1)
    (sq : ∀ q, q < d → v (s+q) = v (s+d+q)) : False := by
  obtain ⟨i,a⟩ := r.edge s
  obtain ⟨j,b⟩ := r.edge (s+d)
  have forward := r.carry hn free last sq a b
  have back := r.carry hn free (by omega : s+d ≤ n+1)
    (fun q h => (sq q h).symm) b a
  by_cases first : B (i+1) ≤ s+d
  · obtain ⟨g,k⟩ := forward first
    have u := (back g).2
    have left := a.1
    have right := b.1
    have f := r.grow i
    have ij := r.reflect (i:=i) (j:=j) (by omega)
    have tr := r.copy hn free last sq a b (by omega)
    have p := (tr (j-i-1) (by omega)).1
    have z := b.2 (i+(j-i-1)) (by omega)
    have len := r.bound (j+(j-i-1))
    apply free i (j-i) (by omega) (by omega)
    intro q hq
    rw [show i+(j-i)=j by omega]
    exact (tr q (by omega)).2
  · obtain ⟨t,p⟩ := r.cell s
    have q : i ≤ t+1 := by
      apply Classical.byContradiction
      intro no
      have := a.2 (t+1) (by omega)
      exact Nat.not_lt_of_ge (Nat.le_of_lt p.2) this
    have e : j ≤ i+1 := by
      apply Classical.byContradiction
      intro no
      have := b.2 (i+1) (by omega)
      omega
    have last' : s+d+d ≤ B (j+1) := by
      apply Classical.byContradiction
      intro no
      exact first (back (by omega)).1
    have end' := r.mono (i:=j+1) (j:=t+3) (by omega)
    have f : t+3 ≤ n := by
      have x := p.1
      have y := r.bound t
      by_cases h : t=0
      · omega
      · have l := r.width (t-1)
        unfold Width Len at l
        rw [show t-1+1=t by omega] at l -- after unfolding length
        omega
    exact r.localNo p hd (by omega) (free.adj (by omega)) (free.adj (by omega)) sq

theorem next {n} (free : Free w n) : Free v (n+1) := by
  intro s d hd last sq
  by_cases h : 3 ≤ n
  · exact r.noSquare h free hd last sq
  have k := r.width 0
  obtain ⟨z,o,t⟩ := zeros k
  unfold Width at k
  have a := r.spelling 0 0 (by omega)
  have b := r.spelling 0 1 (by omega)
  have c := r.spelling 0 2 (by omega)
  simp only [r.zero, Nat.zero_add,letter,z,o,t] at a b c
  have e := sq 0 hd
  have u : s = 0 ∨ s = 1 := by omega
  rw [show d=1 by omega] at e
  rcases u with rfl|rfl <;> simp at e <;> omega
end Rows
end Lac
