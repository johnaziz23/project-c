prelude
import Zugzwang

namespace Zugzwang
open Game

-- If just one player has moves, no local inequalities are necessary.
def plusN : Nat → Game
  | 0 => mk [] []
  | n+1 => mk [plusN n] []

def minusN : Nat → Game
  | 0 => mk [] []
  | n+1 => mk [] [minusN n]

theorem upCert (n : Nat) : Rep (plusN n) n 0 := by
  induction n with
  | zero => exact .zero
  | succ n ih => exact .pos ih (by omega)

theorem downCert (n : Nat) : Rep (minusN n) (-(n:Int)) 0 := by
  induction n with
  | zero => exact .zero
  | succ n ih =>
    rw [show -((n+1:Nat):Int) = -(n:Int)-1 by omega]
    exact .neg ih (by omega)

theorem bounds (n : Nat) (g : Game) (h : sizeOf g ≤ n) :
    g ≼ plusN n ∧ minusN n ≼ g := by
  induction n generalizing g with
  | zero => cases g; simp at h; omega
  | succ n ih =>
    constructor
    · rw [le]
      refine ⟨?_, by simp [plusN,R]⟩
      intro a ha t
      have u := smallL ha
      exact left (trans t (ih a (by omega)).1) (a := plusN n) (by simp [plusN,L])
        (refl _)
    · rw [le]
      refine ⟨by simp [minusN,L], ?_⟩
      intro b hb t
      have u := smallR hb
      exact right (trans (ih b (by omega)).2 t) (b := minusN n) (by simp [minusN,R])
        (refl _)

theorem noRight (g : Game) (empty : ∀ b, b ∈ R g → False)
    (n : Nat) (h : g ≼ plusN n) : ∃ d m k, Rep d m k ∧ Eqv g d := by
  induction n with
  | zero =>
    refine ⟨_,_,_,upCert 0,h,?_⟩
    rw [le]
    exact ⟨by simp [plusN,L],fun b hb => (empty b hb).elim⟩
  | succ n ih =>
    by_cases t : g ≼ plusN n
    · exact ih t
    refine ⟨_,_,_,upCert (n+1),h,?_⟩
    rw [le]
    exact ⟨by simpa [plusN,L] using t,fun b hb => (empty b hb).elim⟩

theorem noLeft (g : Game) (empty : ∀ a, a ∈ L g → False)
    (n : Nat) (h : minusN n ≼ g) : ∃ d m k, Rep d m k ∧ Eqv g d := by
  induction n with
  | zero =>
    refine ⟨_,_,_,downCert 0,?_,h⟩
    rw [le]
    exact ⟨fun a ha => (empty a ha).elim,by simp [minusN,R]⟩
  | succ n ih =>
    by_cases t : minusN n ≼ g
    · exact ih t
    refine ⟨_,_,_,downCert (n+1),?_,h⟩
    rw [le]
    exact ⟨fun a ha => (empty a ha).elim,by simpa [minusN,R] using t⟩

-- Literal paired quantification, including vacuous instances.
theorem paired_6_6 (g : Game)
    (h : ∀ a, a ∈ L g → ∀ b, b ∈ R g → ContextLT a g ∧ ContextLT g b) :
    ∃ (d : Game) (m : Int) (k : Nat), Rep d m k ∧
      ∀ z turn, second g z turn ↔ second d z turn := by
  have main : ∃ d m k, Rep d m k ∧ Eqv g d := by
    have bd := bounds (sizeOf g) g (Nat.le_refl _)
    by_cases hl : ∃ a, a ∈ L g
    · by_cases hr : ∃ b, b ∈ R g
      · obtain ⟨a,ha⟩ := hl
        obtain ⟨b,hb⟩ := hr
        simp only [ContextLT,context] at h
        exact weak_zugzwang g (fun x hx => (h x hx b hb).1) (fun y hy => (h a ha y hy).2)
      · exact noRight g (fun b hb => hr ⟨b,hb⟩) _ bd.1
    · exact noLeft g (fun a ha => hl ⟨a,ha⟩) _ bd.2
  obtain ⟨d,m,k,c,f,b⟩ := main
  refine ⟨d,m,k,c,?_⟩
  intro z turn
  have u := (context _ _).mpr f z
  have v := (context _ _).mpr b z
  cases turn
  · exact ⟨u.2,v.2⟩
  · exact ⟨v.1,u.1⟩

#print axioms paired_6_6
end Zugzwang
