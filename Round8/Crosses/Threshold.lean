prelude
import Crosses
import Init.Data.Fin.Lemmas

namespace K4n
open Radial Ret

-- Each ordered pair (i,j) is one edge of K(4,n). P and Q give its
-- forbidden local color at the left and right endpoint respectively.
def Colorable (n k : Nat) :=
  ∀ P Q : Fin n → Fin 4 → Fin k,
  ∃ x : Fin 4 → Fin k, ∃ y : Fin n → Fin k,
    ∀ j i, ¬ (x i = P j i ∧ y j = Q j i)

def Chromatic (n k : Nat) :=
  0 < k ∧ Colorable n k ∧ ∀ m, 0 < m → Colorable n m → k ≤ m

def digit (t : Token) : Fin 3 :=
  ⟨val t, by cases t <;> decide⟩
def token (u : Fin 3) := readT u.val
theorem dt : ∀ u, digit (token u) = u := by
  intro u
  have : u=0 ∨ u=1 ∨ u=2 := by omega
  rcases this with rfl|rfl|rfl <;> rfl
theorem td : ∀ u, token (digit u) = u := by decide +kernel

def pack (x : Fin 4 → Fin 3) : W :=
  ⟨token (x 0), token (x 1), token (x 2), token (x 3)⟩
def unpack (w : W) (i : Fin 4) : Fin 3 :=
  match i with
  | 0 => digit w.first
  | 1 => digit w.second
  | 2 => digit w.third
  | 3 => digit w.fourth

theorem pu (w : W) : pack (unpack w) = w := by
  change W.mk (token (digit w.first)) (token (digit w.second))
    (token (digit w.third)) (token (digit w.fourth)) = w
  simp only [td]
theorem fourCases (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
theorem up (x : Fin 4 → Fin 3) (i : Fin 4) : unpack (pack x) i = x i := by
  rcases fourCases i with rfl|rfl|rfl|rfl <;> exact dt _

theorem forbidden_iff (v p q : W) (y : Token) :
    forbid v p q y = false ↔ ∀ i,
      ¬ (unpack v i = unpack p i ∧ digit y = unpack q i) := by
  have inj (s t : Token) : digit s = digit t ↔ s=t :=
    ⟨fun h => by simpa only [td] using congrArg token h, congrArg digit⟩
  have all4 (P : Fin 4 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
    refine ⟨fun h => ⟨h _,h _,h _,h _⟩, ?_⟩
    rintro ⟨a,b,c,d⟩ i
    rcases fourCases i with rfl|rfl|rfl|rfl
    · exact a
    · exact b
    · exact c
    · exact d
  rw [all4]
  simp [forbid,unpack,inj,and_assoc]

theorem three (n : Nat) : Colorable n 3 ↔ n ≤ 16 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    obtain ⟨x,y,c⟩ := h (fun j => unpack (row j.val).1) (fun j => unpack (row j.val).2)
    apply large (n:=n) (by omega)
    refine ⟨pack x,fun j => token (y j),fun j => (forbidden_iff ..).mpr ?_⟩
    intro i
    rw [up,dt]
    exact c j i
  · intro h P Q
    obtain ⟨v,u,c⟩ := small h (fun j => (pack (P j),pack (Q j)))
    refine ⟨unpack v,fun j => digit (u j),fun j i => ?_⟩
    simpa only [up] using (forbidden_iff _ _ _ _).mp (c j) i

-- The first two vertices on the left have at most four joint choices
-- with one or two colors. Use one right vertex to block each choice.
theorem lower {n k : Nat} (hn : 4 ≤ n) (hk : 0 < k) (h : k ≤ 2) :
    ¬ Colorable n k := by
  let z : Fin k := ⟨0,hk⟩
  let d (a : Nat) : Fin k := ⟨a % k,Nat.mod_lt _ hk⟩
  let P (j : Fin n) (i : Fin 4) := if i=0 then d (j.val / 2) else d (j.val % 2)
  let Q (_ : Fin n) (i : Fin 4) := if i=0 then z else d 1
  intro bad
  obtain ⟨x,y,c⟩ := bad P Q
  let j : Fin n := ⟨2*(x 0).val + (x 1).val, by omega⟩
  have a : j.val / 2 = (x 0).val := by dsimp [j]; omega
  have b : j.val % 2 = (x 1).val := by dsimp [j]; omega
  by_cases u : y j = z
  · apply c j 0
    refine ⟨?_, u⟩
    change x 0 = d (j.val / 2)
    rw [a]
    exact Fin.ext (Nat.mod_eq_of_lt (x 0).isLt).symm
  · apply c j 1
    have nz : (y j).val ≠ 0 := fun e => u (Fin.ext e)
    constructor
    · change x 1 = d (j.val % 2)
      rw [b]
      exact Fin.ext (Nat.mod_eq_of_lt (x 1).isLt).symm
    · change y j = d 1
      apply Fin.ext
      change (y j).val = 1 % k
      rw [Nat.mod_eq_of_lt (by omega : 1 < k)]
      omega

-- Four colors: choose one of the 256 words not recorded by any P row.
def code (x : Fin 4 → Fin 4) :=
  (x 0).val + 4*((x 1).val + 4*((x 2).val + 4*(x 3).val))
theorem decode (j : Nat) (h : j < 256) : ∃ x, code x = j := by
  let d (u : Nat) : Fin 4 := ⟨u%4,by omega⟩
  let x (i : Fin 4) : Fin 4 := match i with
    | 0 => d j
    | 1 => d (j/4)
    | 2 => d (j/16)
    | 3 => d (j/64)
  refine ⟨x,?_⟩
  change j%4 + 4*(j/4%4 + 4*(j/16%4 + 4*(j/64%4))) = j
  omega

theorem spare : ∀ a b c : Fin 4, ∃ y : Fin 4, y ≠ a ∧ y ≠ b ∧ y ≠ c := by
  intro a b c
  apply Classical.byContradiction
  intro f
  have l (y : Fin 4) : y=a ∨ y=b ∨ y=c := by
    apply Classical.byContradiction
    intro h
    exact f ⟨y,fun e => h (.inl e),fun e => h (.inr (.inl e)),fun e => h (.inr (.inr e))⟩
  have := l 0
  have := l 1
  have := l 2
  have := l 3
  omega

theorem upper {n : Nat} (hn : n < 256) : Colorable n 4 := by
  intro P Q
  have all : Cover (fun _ : Fin n => True) n :=
    ⟨fun i j => i=j.val,fun _ _ _ a b => Fin.ext (a.symm.trans b),
      fun j _ => ⟨j.val,j.isLt,rfl⟩⟩
  have used : Cover (fun a => ∃ j, code (P j) = a) n :=
    all.image (fun j => code (P j)) (by rintro _ ⟨j,h⟩; exact ⟨j,trivial,h⟩)
  obtain ⟨a,ha,miss⟩ := used.avoid hn
  obtain ⟨x,hx⟩ := decode a ha
  have ok (j : Fin n) : ∃ y, ∀ i, ¬ (x i = P j i ∧ y = Q j i) := by
    have diff : ∃ i, x i ≠ P j i := by
      apply Classical.byContradiction
      intro f
      have e : x = P j := funext fun i => Classical.byContradiction fun b => f ⟨i,b⟩
      exact miss ⟨j,by rw [← e,hx]⟩
    obtain ⟨i,hi⟩ := diff
    rcases fourCases i with rfl|rfl|rfl|rfl
    · obtain ⟨y,u,v,w⟩ := spare (Q j 1) (Q j 2) (Q j 3)
      refine ⟨y,fun i => ?_⟩
      rcases fourCases i with rfl|rfl|rfl|rfl <;> simp [hi,u,v,w]
    · obtain ⟨y,u,v,w⟩ := spare (Q j 0) (Q j 2) (Q j 3)
      refine ⟨y,fun i => ?_⟩
      rcases fourCases i with rfl|rfl|rfl|rfl <;> simp [hi,u,v,w]
    · obtain ⟨y,u,v,w⟩ := spare (Q j 0) (Q j 1) (Q j 3)
      refine ⟨y,fun i => ?_⟩
      rcases fourCases i with rfl|rfl|rfl|rfl <;> simp [hi,u,v,w]
    · obtain ⟨y,u,v,w⟩ := spare (Q j 0) (Q j 1) (Q j 2)
      refine ⟨y,fun i => ?_⟩
      rcases fourCases i with rfl|rfl|rfl|rfl <;> simp [hi,u,v,w]
  exact ⟨x,fun j => Classical.choose (ok j),fun j => Classical.choose_spec (ok j)⟩

theorem threshold (n : Nat) (lo : 4 ≤ n) (hi : n ≤ 255) :
    Chromatic n (if n ≤ 16 then 3 else 4) := by
  split
  · rename_i h
    exact ⟨by decide,(three n).mpr h,fun _ hm c =>
      Classical.byContradiction fun b => lower lo hm (by omega) c⟩
  · rename_i h
    refine ⟨by decide,upper (by omega),?_⟩
    intro m hm c
    by_cases e : m=3
    · subst m
      exact (h ((three n).mp c)).elim
    · exact Classical.byContradiction fun b => lower lo hm (by omega) c

#print axioms three
#print axioms threshold
end K4n
