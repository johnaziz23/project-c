prelude
import Result
import Cuts

namespace ZeroSets
open Fan CutLine Classical
abbrev Opens := Region → Prop

structure Topology (O : Opens) : Prop where
  top : O (fun _ => True)
  unions : ∀ R : Region → Prop, (∀ U, R U → O U) → O (fun p => ∃ U, R U ∧ U p)
  inter : ∀ U V, O U → O V → O (fun p => U p ∧ V p)

def Continuous (O : Opens) (f : Pt → Real) :=
  ∀ V, Open V → O (fun x => V (f x))

def ZeroSet (O : Opens) (A : Region) :=
  ∃ f, Continuous O f ∧ ∀ x, A x ↔ f x = embed 0

def ZerSigma (O : Opens) (A : Region) :=
  ∃ Z : Nat → Region, (∀ i, ZeroSet O (Z i)) ∧ ∀ x, A x ↔ ∃ i, Z i x

def CozDelta (O : Opens) (A : Region) :=
  ∃ U : Nat → Region, (∀ i, ZeroSet O (opp (U i))) ∧ ∀ x, A x ↔ ∀ i, U i x

def CZ (O : Opens) (A : Region) := ZerSigma O A ∧ CozDelta O A
def Qf (O : Opens) := ∀ A, CZ O A

def Hausdorff (O : Opens) :=
  ∀ p q : Pt, p ≠ q → ∃ U V, O U ∧ O V ∧ U p ∧ V q ∧ ∀ x, U x → ¬ V x

def Tychonoff (O : Opens) := Hausdorff O ∧
  ∀ (p : Pt) (A : Region), O (opp A) → ¬ A p →
    ∃ f, Continuous O f ∧ f p = embed 0 ∧ (∀ x, A x → f x = embed 1) ∧
      ∀ x, Le (embed 0) (f x) ∧ Le (f x) (embed 1)

def Normal (O : Opens) :=
  ∀ A B, O (opp A) → O (opp B) → (∀ p, A p → ¬ B p) →
    ∃ U V, O U ∧ O V ∧ (∀ p, A p → U p) ∧ (∀ p, B p → V p) ∧ ∀ p, U p → ¬V p

variable {O : Opens}

theorem localOpen (T : Topology O) (A : Region)
    (h : ∀ p, A p → ∃ U, O U ∧ U p ∧ ∀ x, U x → A x) : O A := by
  let R : Region → Prop := fun U => O U ∧ ∀ x, U x → A x
  have e : A = (fun p => ∃ U, R U ∧ U p) := by
    apply funext
    intro p
    apply propext
    constructor
    · intro a
      obtain ⟨U,u,b,c⟩ := h p a
      exact ⟨U,⟨u,c⟩,b⟩
    · rintro ⟨U,⟨_,c⟩,b⟩
      exact c p b
  rw [e]
  exact T.unions R (fun _ a => a.1)

variable (D : Nat → Region)

-- The first failed clopen test determines a positive rational value.
def Prefix (n : Nat) : Region := fun x => ∀ j, j < n → D j x
def First (x : Pt) (n : Nat) := Prefix D n x ∧ ¬D n x

theorem prefixOpen (T : Topology O) (h : ∀ j, O (D j)) (n : Nat) :
    O (Prefix D n) := by
  induction n with
  | zero =>
    have e : Prefix D 0 = fun _ => True := by funext x; simp [Prefix]
    rw [e]; exact T.top
  | succ n ih =>
    have e : Prefix D (n+1) = fun x => Prefix D n x ∧ D n x := by
      funext x
      apply propext
      constructor
      · exact fun k => ⟨fun j l => k j (by omega), k n (by omega)⟩
      · rintro ⟨a,b⟩ j l
        by_cases u : j=n
        · exact u.symm ▸ b
        · exact a j (by omega)
    rw [e]
    exact T.inter _ _ ih (h n)

theorem firstExists (x : Pt) (n : Nat) (h : ¬D n x) : ∃ i, First D x i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ j, j < n ∧ ¬D j x
    · obtain ⟨j,b,f⟩ := e
      exact ih j b f
    · exact ⟨n,fun j b => byContradiction fun u => e ⟨j,b,u⟩,h⟩

def Reading (x : Pt) (q : Rat) :=
  ((∀ i, D i x) ∧ q = 0) ∨ ∃ i, First D x i ∧ q = weight i

theorem existsReading (x : Pt) : ∃ q, Reading D x q := by
  by_cases h : ∃ n, ¬D n x
  · obtain ⟨n,f⟩ := h
    obtain ⟨i,b⟩ := firstExists D x n f
    exact ⟨_,.inr ⟨i,b,rfl⟩⟩
  · exact ⟨0,.inl ⟨fun j => byContradiction fun e => h ⟨j,e⟩,rfl⟩⟩

noncomputable def value (x : Pt) := choose (existsReading D x)
theorem spec (x : Pt) : Reading D x (value D x) := choose_spec (existsReading D x)

theorem pin {n : Nat} {x : Pt} (f : First D x n) : value D x = weight n := by
  rcases spec D x with ⟨a,_⟩|⟨i,b,e⟩
  · exact (f.2 (a n)).elim
  · have hi : ¬ i < n := fun k => b.2 (f.1 i k)
    have hn : ¬ n < i := fun k => f.2 (b.1 n k)
    rwa [show n = i by omega]

theorem zero_iff (x : Pt) :
    (∀ i, D i x) ↔ embed (value D x) = embed 0 := by
  rcases spec D x with ⟨a,e⟩|⟨i,b,e⟩
  · exact ⟨fun _ => congrArg embed e,fun _ => a⟩
  · rw [e]
    exact ⟨fun h => (b.2 (h i)).elim,fun h => (notZero (positive i) h).elim⟩

theorem continuousValue (T : Topology O) (h : ∀ i, O (D i) ∧ O (opp (D i))) :
    Continuous O (fun x => embed (value D x)) := by
  intro V hv
  apply localOpen T
  intro x hx
  change V (embed (value D x)) at hx
  have op := prefixOpen D T (fun j => (h j).1)
  rcases spec D x with ⟨all,e⟩|⟨i,f,e⟩
  · rw [e] at hx
    obtain ⟨p,q,hp,hq,sub⟩ := hv _ hx
    obtain ⟨n,hn⟩ := small q (below_embed.mp hq)
    refine ⟨Prefix D n,op n,fun j _ => all j,?_⟩
    intro y hy
    change V (embed (value D y))
    rcases spec D y with ⟨_,g⟩|⟨j,b,g⟩
    · rwa [g]
    · rw [g]
      have u : ¬j < n := fun k => b.2 (hy j k)
      exact sub _ (CutLine.trans (show p < 0 from hp) (positive j))
        (below_embed.mpr (hn j (by omega)))
  · refine ⟨fun y => First D y i,T.inter _ _ (op i) (h i).2,f,?_⟩
    intro y hy
    change V (embed (value D y))
    rwa [pin D hy,←e]

theorem clopenIntersection (T : Topology O) (h : ∀ i, O (D i) ∧ O (opp (D i))) :
    ZeroSet O (fun x => ∀ i, D i x) :=
  ⟨_,continuousValue D T h,zero_iff D⟩

end ZeroSets
