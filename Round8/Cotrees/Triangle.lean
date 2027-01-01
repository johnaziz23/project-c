prelude
import Init.Data.List.Pairwise
import Init.Omega
namespace Triangle
open Classical
abbrev Sub (E : Type) := E → Prop
variable {E : Type}
def le (s t : Sub E) := ∀ e, s e → t e
def nonempty (s : Sub E) := ∃ e, s e
def erase (s : Sub E) (a : E) := fun e => s e ∧ e≠a

structure System (E : Type) where
  edges : List E
  all : ∀ e, e ∈ edges
  tri : E → E → E → Prop
  left : ∀ {a b c}, tri a b c → tri b a c
  right : ∀ {a b c}, tri a b c → tri c b a
  distinct : ∀ {a b c}, tri a b c → a≠b ∧ a≠c ∧ b≠c

noncomputable def size (s : Sub E) : List E → Nat
| [] => 0
| a::l => (if s a then 1 else 0) + size s l

theorem sizeLe {s t : Sub E} (h : le s t) (l : List E) :
    size s l ≤ size t l ∧ (∀ a, a ∈ l → t a → ¬s a → size s l < size t l) := by
  induction l with
  | nil => simp [size]
  | cons b l ih =>
    rw [size,size]
    obtain ⟨u,v⟩ := ih
    have q : (if s b then 1 else 0) ≤ (if t b then 1 else (0:Nat)) := by
      by_cases k : s b
      · simp [k,h b k]
      · simp [k]
    refine ⟨by omega,?_⟩
    intro a e i j
    cases List.mem_cons.mp e with
    | inl z =>
      subst a
      rw [if_neg j,if_pos i]
      omega
    | inr z =>
      have := v a z i j
      omega

variable (g : System E)

-- One missing edge in a triangle can be supplied.
def free (s : Sub E) := ∃ a b c, g.tri a b c ∧ s a ∧ ¬s b ∧ ¬s c
def triple (s : Sub E) := ∃ a b c, g.tri a b c ∧ s a ∧ s b ∧ s c

-- A dependence is a nonempty subfamily summing to zero in every column.
def even (s : Sub E) :=
  ∀ a b c, g.tri a b c → (s a ↔ ((s b ∧ ¬s c) ∨ (¬s b ∧ s c)))

def cotree (s : Sub E) := ∀ t, le t s → nonempty t → ¬even g t

inductive Clears : Sub E → Prop
| done {s} : ¬nonempty s → Clears s
| supply {a b c s} : g.tri a b c → s a → ¬s b → ¬s c → Clears (erase s a) → Clears s

theorem parity (s : Sub E) : even g s ↔ ¬free g s ∧ ¬triple g s := by
  constructor
  · intro p
    constructor
    · rintro ⟨a,b,c,t,i,j,k⟩
      cases (p a b c t).mp i with
      | inl h => exact j h.1
      | inr h => exact k h.2
    · rintro ⟨a,b,c,t,i,j,k⟩
      cases (p a b c t).mp i with
      | inl h => exact h.2 k
      | inr h => exact h.1 j
  · rintro ⟨u,v⟩ a b c t
    constructor
    · intro i
      by_cases j : s b
      · exact .inl ⟨j,fun k => v ⟨a,b,c,t,i,j,k⟩⟩
      · exact .inr ⟨j,byContradiction fun k => u ⟨a,b,c,t,i,j,k⟩⟩
    · intro h
      apply byContradiction
      intro i
      cases h with
      | inl z => exact u ⟨b,a,c,g.left t,z.1,i,z.2⟩
      | inr z => exact u ⟨c,b,a,g.right t,z.2,z.1,i⟩

-- Work with complements: a proper closed subgraph misses a nonempty s
-- and admits no triangle with just one edge in s.
def maximal (s : Sub E) :=
  nonempty s ∧ ¬free g s ∧ ∀ t, le t s → nonempty t → ¬free g t → le s t

theorem refineFlat (s : Sub E) (n : nonempty s) (z : ¬free g s) :
    ∃ t, le t s ∧ maximal g t := by
  suffices ∀ k r, size r g.edges ≤ k → nonempty r → ¬free g r → ∃ t, le t r ∧ maximal g t
    from this _ s (Nat.le_refl _) n z
  intro k
  induction k with
  | zero =>
    intro r p a _
    obtain ⟨e,h⟩ := a
    have := (sizeLe (s:=fun _ => False) (t:=r) (fun _ b => b.elim)
      g.edges).2 e (g.all _) h (fun f => f)
    omega
  | succ k ih =>
    intro r p a b
    by_cases bad : ∃ t, le t r ∧ nonempty t ∧ ¬free g t ∧ ¬le r t
    · obtain ⟨t,i,j,m,w⟩ := bad
      have y : ∃ e, r e ∧ ¬t e := by
        apply byContradiction
        intro q
        exact w fun e h => byContradiction fun f => q ⟨e,h,f⟩
      obtain ⟨e,u,v⟩ := y
      have := (sizeLe i g.edges).2 e (g.all _) u v
      obtain ⟨o,l,h⟩ := ih t (by omega) j m
      exact ⟨o,fun x f => i x (l x f),h⟩
    · exact ⟨r,fun _ f => f,a,b,fun t i j m => byContradiction fun w => bad ⟨t,i,j,m,w⟩⟩

theorem stuck {s : Sub E} (a : nonempty s) (b : ¬free g s) : ¬Clears g s := by
  intro h
  cases h with
  | done m => exact m a
  | supply t i j k _ => exact b ⟨_,_,_,t,i,j,k⟩

theorem classification :
    (∀ s, cotree g s → Clears g s) ↔
    (∀ s, maximal g s → ¬triple g s) := by
  constructor
  · intro h s z p
    apply stuck g z.1 z.2.1
    apply h s
    intro t u v q
    have a := (parity g t).mp q
    have b := z.2.2 t u v a.1
    obtain ⟨i,j,k,r,d,e,f⟩ := p
    exact a.2 ⟨i,j,k,r,b i d,b j e,b k f⟩
  · intro h s
    suffices ∀ k r, size r g.edges ≤ k → cotree g r → Clears g r
      from this _ s (Nat.le_refl _)
    intro k
    induction k with
    | zero =>
      intro r p _
      apply Clears.done
      rintro ⟨a,e⟩
      have := (sizeLe (s:=fun _ => False) (t:=r) (fun _ b => b.elim)
        g.edges).2 a (g.all _) e (fun f => f)
      omega
    | succ k ih =>
      intro r p q
      by_cases n : nonempty r
      · have f : free g r := by
          apply byContradiction
          intro m
          obtain ⟨t,u,v⟩ := refineFlat g r n m
          exact q t u v.1 ((parity g t).mpr ⟨v.2.1,h t v⟩)
        obtain ⟨a,b,c,y,i,j,l⟩ := f
        apply Clears.supply y i j l
        have u : le (erase r a) r := fun _ e => e.1
        have := (sizeLe u g.edges).2 a (g.all _) i (fun e => e.2 rfl)
        exact ih _ (by omega) (fun t v => q t (fun e z => u e (v e z)))
      · exact Clears.done n
#print axioms classification
end Triangle
