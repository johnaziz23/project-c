prelude
import Obstruction
namespace Fan
open Classical Pt
variable (l : Free) (C : Region)
noncomputable def approx (n : Nat) : Region
| a f => C (a f)
| b v => if v.col ≤ n then C (b v) else l.large (fun k => C (a (v.row k)))
| d v k => if v.col ≤ n then (if k≤n then C (d v k) else C (b v)) else C (a (v.row k))

def bound (f : Row) : Nat → Nat
| 0 => f 0
| i+1 => max (bound f i) (f (i+1))
theorem upto (f : Row) (j n : Nat) (h : j≤n) : f j ≤ bound f n := by
  induction n with
  | zero =>
    have : j=0 := by omega
    rw [this,bound]
    exact Nat.le_refl _
  | succ n ih =>
    rw [bound]
    by_cases z : j=n+1
    · rw [z]; omega
    · have := ih (by omega)
      omega

theorem stable (n : Nat) (p : Pt) (h : (match p with
    | a _ => 0
    | b v => v.col
    | d v k => max v.col k) ≤ n) :
    approx l C n p ↔ C p := by
  cases p with
  | a f => exact Iff.rfl
  | b v => rw [approx,if_pos h]
  | d v k =>
    change max v.col k ≤ n at h
    rw [approx,if_pos (show v.col ≤ n by omega),if_pos (show k≤n by omega)]

theorem agrees (n : Nat) (f : Row) (v : Branch) (k : Nat)
    (e : v.row k=f) (h : bound f n + 1 ≤ f v.col) :
    approx l C n (d v k) ↔ approx l C n (a f) := by
  have z : ¬v.col≤n := fun j => by
    have := upto f _ _ j
    omega
  simp only [approx,if_neg z,e]

theorem along (n : Nat) (v : Branch) :
    l.large (fun k => (approx l C n (d v k) ↔ approx l C n (b v))) := by
  by_cases h : v.col ≤ n
  · apply l.up (l.tail (n+1))
    intro k i
    simp only [approx,if_pos h,if_neg (show ¬k≤n by omega)]
  · simp only [approx,if_neg h]
    let R := fun k => C (a (v.row k))
    by_cases z : l.large R
    · exact l.up z fun _ r => ⟨fun _ => z,fun _ => r⟩
    · exact l.up (l.ultra R z) fun _ r => ⟨fun a => (r a).elim,fun b => (z b).elim⟩

theorem continuous (n : Nat) : Clop l (approx l C n) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · exact fun f h => ⟨bound f n+1,fun v k e j => (agrees l C n f v k e j).mpr h⟩
  · exact fun v h => l.up (along l C n v) fun _ z => z.mpr h
  · exact fun f h => ⟨bound f n+1,fun v k e j => mt (agrees l C n f v k e j).mp h⟩
  · exact fun v h => l.up (along l C n v) fun _ z => mt z.mp h

def stage : Pt → Nat
| a _ => 0
| b v => v.col
| d v k => max v.col k

-- C is a countable union of countable intersections of clopens.
def zeroSigma := ∃ D : Nat → Nat → Region, (∀ i j, Clop l (D i j)) ∧
   ∀ x, C x ↔ ∃ i, ∀ j, D i j x

theorem ambiguous : zeroSigma l C := by
  refine ⟨fun i j => approx l C (i+j),fun _ _ => continuous l C _,?_⟩
  intro p
  constructor
  · exact fun h => ⟨stage p,fun j => (stable l C _ p (show stage p ≤ stage p+j by omega)).mpr h⟩
  · rintro ⟨i,h⟩
    exact (stable l C _ p (show stage p ≤ i+stage p by omega)).mp (h (stage p))

theorem separates (p q : Pt) (h : p≠q) :
    ∃ D, Clop l D ∧ D p ∧ ¬D q := by
  let n := stage p + stage q
  let U : Region := fun x => p=x
  refine ⟨_,continuous l U n,?_,?_⟩
  · exact (stable l U n p (show stage p ≤ n by unfold n; omega)).mpr rfl
  · exact mt (stable l U n q (show stage q ≤ n by unfold n; omega)).mp h

theorem counterexample : (∀ C, zeroSigma l C ∧ zeroSigma l (opp C)) ∧ ¬Normal l :=
  ⟨fun C => ⟨ambiguous l C,ambiguous l (opp C)⟩,nonnormal l⟩

#print axioms top
#print axioms union
#print axioms inter
#print axioms base
#print axioms separates
#print axioms counterexample
end Fan
