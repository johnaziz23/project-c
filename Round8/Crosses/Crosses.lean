prelude
import Cover
namespace Radial
open Ret
inductive Token where
| a | b | c
deriving DecidableEq
open Token

instance allT (P : Token → Prop) [∀ x, Decidable (P x)] : Decidable (∀ x, P x) :=
  if h : P a ∧ P b ∧ P c then isTrue (fun x => by cases x; exact h.1; exact h.2.1; exact h.2.2)
  else isFalse (fun u => h ⟨u _,u _,u _⟩)

structure W where
  first : Token
  second : Token
  third : Token
  fourth : Token
deriving DecidableEq

instance allW (P : W → Prop) [∀ x, Decidable (P x)] : Decidable (∀ x, P x) :=
  if h : ∀ i j k l, P ⟨i,j,k,l⟩ then isTrue (fun x => h x.first x.second x.third x.fourth)
  else isFalse (fun u => h (fun _ _ _ _ => u _))

def forbid (v p q : W) (y : Token) : Bool :=
  ((v.first==p.first)&&(y==q.first)) || ((v.second==p.second)&&(y==q.second)) ||
  ((v.third==p.third)&&(y==q.third)) || ((v.fourth==p.fourth)&&(y==q.fourth))
def blocked (p q v : W) := forbid v p q a && forbid v p q b && forbid v p q c
def tokens := [a,b,c]
def space := tokens.flatMap fun x => tokens.flatMap fun y => tokens.flatMap fun z =>
  tokens.map fun w => W.mk x y z w

theorem inside : ∀ x : W, x ∈ space := by decide +kernel

def zero : W := ⟨a,a,a,a⟩
def shift (i : Token) : Token → Token
  | .a => i
  | .b => match i with | .a => b | .b => c | .c => a
  | .c => match i with | .a => c | .b => a | .c => b

def turn (p v : W) := W.mk (shift p.first v.first) (shift p.second v.second)
  (shift p.third v.third) (shift p.fourth v.fourth)
theorem rot : ∀ i x : Token, (shift i x == i)=(x==a) := by decide +kernel
theorem reverse : ∀ i x : Token, shift i (shift i (shift i x)) = x := by decide +kernel
theorem size : ∀ q : W, (space.filter (blocked zero q)).length ≤ 5 := by decide +kernel

def val : Token → Nat | a => 0 | b => 1 | c => 2
def idx (v : W) := val v.first+3*(val v.second+3*(val v.third+3*val v.fourth))
def readT (x : Nat) := if x=0 then a else if x=1 then b else c
theorem trit (n : Nat) : val (readT (n%3))=n%3 := by
  unfold readT
  split <;> (try split) <;> simp only [val] <;> omega

theorem onto (j : Nat) (k : j<81) : ∃ v, idx v=j := by
  refine ⟨⟨readT (j%3),readT (j/3%3),readT (j/3/3%3),readT (j/3/3/3%3)⟩,?_⟩
  simp only [idx,trit]
  omega

theorem capacity (p q : W) : Cover (fun v => blocked p q v=true) 5 := by
  have h := (Cover.elem (space.filter (blocked zero q))).raise (size q)
  apply Cover.image h (turn p)
  intro v f
  let w := turn p (turn p v)
  have r : turn p w=v := by simp only [w,turn,reverse]
  have k : blocked p q (turn p w) = blocked zero q w := by
    simp only [blocked,forbid,turn,zero,rot]
  refine ⟨w,List.mem_filter.mpr ⟨inside _,?_⟩,r⟩
  rw [← k,r]
  exact f

def Solves {n : Nat} (F : Fin n → W × W) :=
  ∃ v : W, ∃ u : Fin n → Token, ∀ i, forbid v (F i).1 (F i).2 (u i)=false

theorem small {n : Nat} (h : n ≤ 16) (F : Fin n → W × W) : Solves F := by
  have all : Cover (fun _ : Fin n => True) n :=
    ⟨fun i j => i=j.val,fun _ x y a b => by cases x; cases y; simp at a b; subst_vars; rfl,
      fun j _ => ⟨j.val,j.isLt,rfl⟩⟩
  have bad : Cover (fun v => ∃ i, blocked (F i).1 (F i).2 v=true) (n*5) :=
    all.branched (fun i v => blocked (F i).1 (F i).2 v=true)
      (fun i _ => capacity _ _) (fun v e => by
        obtain ⟨i,g⟩ := e
        exact ⟨i,trivial,g⟩)
  have projected : Cover (fun j => ∃ v, (∃ i, blocked (F i).1 (F i).2 v=true) ∧ idx v=j)
      (n*5) := bad.image idx (fun _ k => k)
  obtain ⟨j,m,r⟩ := projected.avoid (show n*5<81 by omega)
  obtain ⟨v,e⟩ := onto j m
  have possible (i : Fin n) : ∃ y, forbid v (F i).1 (F i).2 y=false := by
    apply Classical.byContradiction
    intro u
    have t (y) : forbid v (F i).1 (F i).2 y=true := by
      cases k : forbid v (F i).1 (F i).2 y
      · exact False.elim (u ⟨y,k⟩)
      rfl
    exact r ⟨v,⟨i,by simp [blocked,t]⟩,e⟩
  exact ⟨v,fun j => Classical.choose (possible j),fun j => Classical.choose_spec (possible j)⟩
#print axioms small

def row : Nat → W × W
| 0 => (⟨a,a,b,b⟩,⟨a,b,c,a⟩)
| 1 => (⟨a,b,a,a⟩,⟨a,b,a,c⟩)
| 2 => (⟨a,b,a,b⟩,⟨b,a,a,c⟩)
| 3 => (⟨a,b,a,c⟩,⟨b,a,a,c⟩)
| 4 => (⟨a,c,c,b⟩,⟨b,a,c,a⟩)
| 5 => (⟨b,a,b,b⟩,⟨b,c,a,a⟩)
| 6 => (⟨b,a,c,a⟩,⟨a,a,b,c⟩)
| 7 => (⟨b,a,c,c⟩,⟨a,a,b,c⟩)
| 8 => (⟨b,b,a,c⟩,⟨a,a,b,c⟩)
| 9 => (⟨b,b,b,b⟩,⟨b,c,a,a⟩)
| 10 => (⟨b,c,b,b⟩,⟨a,b,a,c⟩)
| 11 => (⟨c,a,a,a⟩,⟨a,b,c,a⟩)
| 12 => (⟨c,b,c,b⟩,⟨b,c,a,a⟩)
| 13 => (⟨c,c,a,a⟩,⟨a,b,c,a⟩)
| 14 => (⟨c,c,b,a⟩,⟨a,a,b,c⟩)
| 15 => (⟨c,c,b,c⟩,⟨a,a,b,c⟩)
| 16 => (⟨c,c,c,b⟩,⟨b,a,c,a⟩)
| _ => (zero,zero)
theorem hits : ∀ v : W, (List.range 17).any (fun i => blocked (row i).1 (row i).2 v) = true := by
  decide +kernel

theorem large {n : Nat} (h : 17 ≤ n) :
    ¬ Solves (fun i : Fin n => row i.val) := by
  rintro ⟨v,u,k⟩
  obtain ⟨j,r,m⟩ := List.any_eq_true.mp (hits v)
  have e : j<17 := by
    change j ∈ [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] at r
    simp at r
    omega
  let i : Fin n := ⟨j,by omega⟩
  have b (y) : forbid v (row j).1 (row j).2 y=true := by
    simp only [blocked,Bool.and_eq_true] at m
    cases y
    · exact m.1.1
    · exact m.1.2
    exact m.2
  exact Bool.false_ne_true ((k i).symm.trans (b (u i)))

#print axioms large
end Radial
