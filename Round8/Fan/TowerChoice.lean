prelude
import Fan
namespace Fan.Choice
open Classical

abbrev Fam := SetN → Prop
def inc (x y : Fam) := ∀ p, x p → y p
def chain (C : Fam → Prop) := ∀ x y, C x → C y → inc x y ∨ inc y x
def sup (C : Fam → Prop) : Fam := fun p => ∃ x, C x ∧ x p
theorem refl (x : Fam) : inc x x := fun _ h => h
theorem trans {x y z} (a : inc x y) (b : inc y z) : inc x z :=
  fun p h => b p (a p h)
theorem eq {x y} (a : inc x y) (b : inc y x) : x=y :=
  funext fun p => propext ⟨a p,b p⟩
theorem part {C x} (t : C x) : inc x (sup C) := fun _ h => ⟨x,t,h⟩

inductive Gen (o : Fam) (s : Fam → Fam) : Fam → Prop
| bot : Gen o s o
| next {x} : Gen o s x → Gen o s (s x)
| limit {C} : (∃ x, C x) → chain C → (∀ x, C x → Gen o s x) → Gen o s (sup C)

variable {o : Fam} {s : Fam → Fam}
def Extreme (o : Fam) (s : Fam → Fam) (x : Fam) :=
  ∀ y, Gen o s y → inc y x → ¬inc x y → inc (s y) x

theorem fixed (infl : ∀ x, inc x (s x)) : ∃ x, Gen o s x ∧ inc (s x) x := by
  have bottom : ∀ x, Gen o s x → inc o x := by
    intro x h
    induction h with
    | bot => exact refl _
    | next _ ih => exact trans ih (infl _)
    | limit nh _ _ ih =>
      obtain ⟨q,v⟩ := nh
      exact trans (ih q v) (part v)
  have dich : ∀ x, Gen o s x → Extreme o s x →
      ∀ y, Gen o s y → inc y x ∨ inc (s x) y := by
    intro x gx ex y gy
    induction gy with
    | bot => exact .inl (bottom x gx)
    | @next z gz ih =>
      cases ih with
      | inr v => exact .inr (trans v (infl z))
      | inl v =>
        by_cases e : inc x z
        · rw [eq v e]
          exact .inr (refl _)
        · exact .inl (ex z gz v e)
    | @limit C nh _ _ ih =>
      by_cases t : inc (sup C) x
      · exact .inl t
      right
      apply byContradiction
      intro b
      apply t
      rintro p ⟨z,k,u⟩
      exact ((ih z k).resolve_right fun q => b (trans q (part k))) p u
  have all : ∀ x, Gen o s x → Extreme o s x := by
    intro x h
    induction h with
    | bot => exact fun y gy _ t => (t (bottom y gy)).elim
    | @next z gz ih =>
      intro y gy a b
      have t := (dich z gz ih y gy).resolve_right b
      by_cases p : inc z y
      · rw [eq t p]
        exact refl _
      · exact trans (ih y gy t p) (infl _)
    | @limit C nh _ gc ih =>
      intro y gy a b
      apply byContradiction
      intro n
      apply b
      rintro p ⟨z,k,v⟩
      by_cases q : inc z y
      · exact q p v
      have t := (dich z (gc z k) (ih z k) y gy).resolve_right
        (fun m => q (trans (infl _) m))
      exact (n (trans (ih z k y gy t q) (part k))).elim
  have c : chain (Gen o s) := fun x y h g =>
    (dich y g (all y g) x h).imp id (trans (infl y))
  have hi : Gen o s (sup (Gen o s)) := .limit ⟨o,.bot⟩ c (fun _ h => h)
  exact ⟨_,hi,part (Gen.next hi)⟩

end Fan.Choice
