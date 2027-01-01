prelude
import TowerChoice
namespace Fan.Choice
open Classical

structure Good (x : Fam) : Prop where
  up : ∀ {P Q}, x P → (∀ n, P n → Q n) → x Q
  both : ∀ {P Q}, x P → x Q → x (fun n => P n ∧ Q n)
  tail : ∀ m, x (fun n => m≤n)
  some : ∀ {P}, x P → ∃ n, P n

def start : Fam := fun P => ∃ k, ∀ i, k≤i → P i
theorem initial : Good start := by
  constructor
  · rintro P Q ⟨k,h⟩ r
    exact ⟨k,fun i e => r _ (h i e)⟩
  · rintro P Q ⟨k,h⟩ ⟨j,r⟩
    exact ⟨max j k,fun i e => ⟨h i (by omega),r i (by omega)⟩⟩
  · exact fun m => ⟨m,fun _ h => h⟩
  · rintro P ⟨k,h⟩
    exact ⟨k,h k (Nat.le_refl _)⟩

theorem closed {C : Fam → Prop} (nh : ∃ x, C x) (c : chain C)
    (h : ∀ x, C x → Good x) : Good (sup C) := by
  constructor
  · rintro P Q ⟨x,k,p⟩ r
    exact ⟨x,k,(h x k).up p r⟩
  · rintro P Q ⟨x,k,p⟩ ⟨y,t,q⟩
    cases c x y k t with
    | inl u => exact ⟨y,t,(h y t).both (u _ p) q⟩
    | inr u => exact ⟨x,k,(h x k).both p (u _ q)⟩
  · obtain ⟨x,k⟩ := nh
    exact fun m => ⟨x,k,(h x k).tail m⟩
  · rintro P ⟨x,k,p⟩
    exact (h x k).some p

def extend (x : Fam) (P : SetN) : Fam := fun Q => x (fun i => P i → Q i)
theorem bigger {x : Fam} (h : Good x) {P : SetN} (z : ¬x (fun i => ¬P i)) :
    inc x (extend x P) ∧ Good (extend x P) ∧ extend x P P := by
  have b : inc x (extend x P) := fun _ q => h.up q (fun _ r _ => r)
  refine ⟨b,⟨?_,?_,fun m => b _ (h.tail m),?_⟩,?_⟩
  · intro A B a y
    exact h.up a fun i r v => y i (r v)
  · intro A B a y
    exact h.up (h.both a y) fun _ r v => ⟨r.1 v,r.2 v⟩
  · intro A a
    apply byContradiction
    intro w
    exact z (h.up a (fun i r v => w ⟨i,r v⟩))
  · exact h.up (h.tail 0) fun _ _ a => a

theorem existsFree : Nonempty Free := by
  have step : ∀ x : Fam, ∃ y, inc x y ∧ (Good x → Good y) ∧
      ((∃ z, Good z ∧ inc x z ∧ ¬inc z x) → ¬inc y x) := by
    intro x
    by_cases b : ∃ z, Good z ∧ inc x z ∧ ¬inc z x
    · obtain ⟨z,r,t,q⟩ := b
      exact ⟨z,t,fun _ => r,fun _ => q⟩
    · exact ⟨x,refl _,id,fun u => (b u).elim⟩
  let s := fun x => choose (step x)
  have spec := fun x => choose_spec (step x)
  obtain ⟨x,h,v⟩ := fixed (o:=start) (s:=s) (fun i => (spec i).1)
  have g : Good x := by
    clear v
    induction h with
    | bot => exact initial
    | @next z _ ih => exact (spec z).2.1 ih
    | limit nh c _ ih => exact closed nh c ih
  refine ⟨⟨x,g.up,g.both,g.tail,g.some,?_⟩⟩
  intro P p
  apply byContradiction
  intro n
  obtain ⟨i,j,k⟩ := bigger g n
  exact (spec x).2.2 ⟨_,j,i,fun r => p (r _ k)⟩ v

#print axioms existsFree
end Fan.Choice
