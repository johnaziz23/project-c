prelude
import Init.Omega
namespace Fan
open Classical
abbrev SetN := Nat → Prop
structure Free where
  large : SetN → Prop
  up : ∀ {P Q}, large P → (∀ n, P n → Q n) → large Q
  both : ∀ {P Q}, large P → large Q → large (fun n => P n ∧ Q n)
  tail : ∀ m, large (fun n => m≤n)
  some : ∀ {P}, large P → ∃ n, P n
  ultra : ∀ P, ¬large P → large (fun n => ¬P n)

abbrev Row := Nat → Nat
structure Branch where
  col : Nat
  row : Nat → Row
  high : ∀ k, k≤row k col

inductive Pt where
| a (f : Row)
| b (v : Branch)
| d (v : Branch) (k : Nat)
open Pt
abbrev Region := Pt → Prop
def opp (U : Region) : Region := fun x => ¬ U x

variable (l : Free)
def Op (U : Region) :=
  (∀ f, U (a f) → ∃ m, ∀ v k, v.row k=f → m≤f v.col → U (d v k)) ∧
  (∀ v, U (b v) → l.large (fun k => U (d v k)))

def Clop (U : Region) := Op l U ∧ Op l (opp U)

theorem top : Op l (fun _ => True) :=
  ⟨fun _ _ => ⟨0,fun _ _ _ _ => True.intro⟩,fun _ _ =>
    l.up (l.tail 0) (fun _ _ => True.intro)⟩

theorem union (R : Region → Prop) (h : ∀ U, R U → Op l U) :
    Op l (fun x => ∃ U, R U ∧ U x) := by
  constructor
  · rintro f ⟨U,t,z⟩
    obtain ⟨m,y⟩ := (h U t).1 f z
    exact ⟨m,fun v k e s => ⟨U,t,y v k e s⟩⟩
  · rintro v ⟨U,t,z⟩
    exact l.up ((h U t).2 v z) fun k q => ⟨U,t,q⟩

theorem inter {U V : Region} (h : Op l U) (g : Op l V) :
    Op l (fun x => U x ∧ V x) := by
  constructor
  · rintro f ⟨p,q⟩
    obtain ⟨m,y⟩ := h.1 f p
    obtain ⟨n,z⟩ := g.1 f q
    exact ⟨max m n,fun v k e s =>
      ⟨y v k e (by omega),z v k e (by omega)⟩⟩
  · rintro v ⟨p,q⟩
    exact l.both (h.2 v p) (g.2 v q)

def star (f : Row) (m : Nat) : Region
| a g => f=g
| b _ => False
| d v k => v.row k=f ∧ m≤f v.col
def spike (w : Branch) (S : SetN) : Region
| a _ => False
| b v => v=w
| d v k => v=w ∧ S k

theorem starClopen (f : Row) (m : Nat) : Clop l (star f m) := by
  refine ⟨⟨?_,fun _ e => False.elim e⟩,?_,?_⟩
  · intro g h
    change f=g at h
    subst g
    exact ⟨m,fun _ _ y z => ⟨y,z⟩⟩
  · intro g h
    exact ⟨0,fun _ _ e _ p => h (p.1.symm.trans e)⟩
  · intro v _
    apply l.up (l.tail (f v.col+1))
    intro k e p
    have y := v.high k
    rw [p.1] at y
    omega

theorem spikeClopen (w : Branch) (S : SetN) (s : l.large S) :
    Clop l (spike w S) := by
  refine ⟨⟨fun _ e => False.elim e,?_⟩,?_,?_⟩
  · intro v h
    exact l.up s fun _ p => ⟨h,p⟩
  · intro f _
    refine ⟨f w.col+1,?_⟩
    intro v _ _ z p
    rw [p.1] at z
    omega
  · intro v h
    exact l.up (l.tail 0) fun _ _ p => h p.1

theorem isolated (w : Branch) (j : Nat) : Clop l (fun x => x=d w j) := by
  refine ⟨⟨by intros; contradiction,by intros; contradiction⟩,?_,?_⟩
  · intro f _
    refine ⟨f w.col+1,?_⟩
    intro v _ _ z p
    cases p
    omega
  · intro v _
    apply l.up (l.tail (j+1))
    intro k z p
    cases p
    omega

theorem base {U : Region} (o : Op l U) {p : Pt} (u : U p) :
    ∃ W, Clop l W ∧ W p ∧ ∀ x, W x → U x := by
  cases p with
  | a f =>
    obtain ⟨m,y⟩ := o.1 f u
    refine ⟨_,starClopen l f m,rfl,?_⟩
    intro x h
    cases x with
    | a g => exact (show f=g from h) ▸ u
    | b v => exact False.elim h
    | d v k => exact y v k h.1 h.2
  | b v =>
    refine ⟨_,spikeClopen l v _ (o.2 v u),rfl,?_⟩
    intro x h
    cases x with
    | a f => exact False.elim h
    | b w => exact (show w=v from h).symm ▸ u
    | d w k =>
      have z := h.2
      change w=v ∧ U (d v k) at h
      rw [h.1]
      exact z
  | d v k => exact ⟨_,isolated l v k,rfl,by rintro _ rfl; exact u⟩
end Fan
