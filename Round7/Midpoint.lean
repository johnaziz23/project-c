prelude
import Init.Data.List.Pairwise
import Init.Omega

namespace Midpoint
inductive Tree where
  | e
  | p (l r : Tree)
open Tree

def size : Tree → Nat
  | e => 0
  | p l r => size l + size r + 1

-- A014486 word read from least to most significant bit (false = zero).
def bits : Tree → List Bool
  | e => []
  | p l r => bits r ++ (false :: (bits l ++ [true]))

def excess : List Bool → Int
  | [] => 0
  | false :: xs => 1 + excess xs
  | true :: xs => -1 + excess xs

def height (t : Tree) : Int :=
  excess ((bits t).take ((bits t).length / 2))

-- A074680, A069770 and the conditional composition A123496.
def rotate : Tree → Tree
  | e => e
  | p e r => p r e
  | p (p a b) r => p a (p b r)

def swap : Tree → Tree
  | e => e
  | p l r => p r l

def localMap (t : Tree) : Tree :=
  match t with
  | p (p (p _ _) _) _ => swap (rotate t)
  | _ => rotate t

theorem local_size (t : Tree) : size (localMap t) = size t := by
  match t with
  | e | p e _ | p (p e _) _ | p (p (p _ _) _) _ =>
    simp [localMap, rotate, swap, size] <;> omega

-- FORK (A122201) applied to A123496: A082358.
def fork (t : Tree) : Tree :=
  match _h : localMap t with
  | e => e
  | p l r => p (fork l) (fork r)
termination_by size t
decreasing_by
  all_goals
    have he := local_size t
    rw [_h, size] at he
    omega

theorem fork_size (t : Tree) : size (fork t) = size t := by
  rw [fork]
  have he := local_size t
  split
  · next h => rw [h] at he; exact he
  · next l r h =>
    rw [h, size] at he
    rw [size, fork_size l, fork_size r]
    exact he
termination_by size t
decreasing_by
  all_goals
    have hh := local_size t
    rename_i hhcase
    rw [hhcase, size] at hh
    omega

-- A057548 encloses the word in a single matched pair.
def step (t : Tree) := p (fork t) e

-- At one these words are 101010 and 101100, respectively.
def start (second : Bool) :=
  if second then p e (p (p e e) e) else p e (p e (p e e))

def path (second : Bool) : Nat → Tree
  | 0 => e
  | 1 => start second
  | n+2 => step (path second (n+1))

def a (second : Bool) (n : Nat) := height (path second n)


def splitSize (t : Tree) (m n : Nat) : Prop :=
  ∃ l r, t = p (p l r) e ∧ size l = m ∧ size r = n

theorem exchange (t : Tree) (m n : Nat) (hs : splitSize t (m+1) n) :
    splitSize (step t) (n+1) (m+1) := by
  obtain ⟨l,r,rfl,hl,hr⟩ := hs
  cases l with
  | e => simp [size] at hl
  | p x y =>
    refine ⟨fork (p r e), fork (p x y), ?_, ?_, ?_⟩
    · unfold step
      rw [fork]
      rfl
    · rw [fork_size, size, hr]; rfl
    · rw [fork_size, hl]

theorem even_shape (b : Bool) (k : Nat) :
    splitSize (path b (2*k+2)) (k+2) k := by
  induction k with
  | zero =>
    change splitSize (step (start b)) 2 0
    cases b
    · refine ⟨fork (p e (p e e)), fork e, ?_, ?_, ?_⟩
      · unfold step; rw [fork]; rfl
      · rw [fork_size]; rfl
      · rw [fork_size]; rfl
    · refine ⟨fork (p (p e e) e), fork e, ?_, ?_, ?_⟩
      · unfold step; rw [fork]; rfl
      · rw [fork_size]; rfl
      · rw [fork_size]; rfl
  | succ k ih =>
    rw [show 2*(k+1)+2 = 2*k+2+2 by omega, path, path]
    exact exchange _ _ _ (exchange _ (k+1) k ih)

theorem odd_shape (b : Bool) (k : Nat) :
    splitSize (path b (2*k+3)) (k+1) (k+2) := by
  rw [show 2*k+3 = 2*k+1+2 by omega,path]
  exact exchange _ (k+1) k (even_shape b k)

@[simp] theorem bits_len (t : Tree) : (bits t).length = 2 * size t := by
  induction t with
  | e => rfl
  | p l r il ir =>
    simp [bits,size,il,ir]
    omega

theorem excess_app (u v : List Bool) :
    excess (u ++ v) = excess u + excess v := by
  induction u with
  | nil => simp [excess]
  | cons b u ih => cases b <;> simp [excess,ih] <;> omega

@[simp] theorem balanced (t : Tree) : excess (bits t) = 0 := by
  induction t with
  | e => rfl
  | p l r il ir => simp [bits,excess_app,excess,il,ir]

theorem take_more (x y : List Bool) (n : Nat) :
    (x ++ y).take (x.length+n) = x ++ y.take n := by
  induction x with
  | nil => simp
  | cons b xs ih =>
    rw [List.length_cons, Nat.succ_add, List.cons_append, List.take_succ_cons, ih]
    rfl

theorem middle (t : Tree) (l r : Tree) (h : t = p (p l r) e) (n : Nat)
    (hn : size t = 1 + ((bits r).length + n)) :
    height t = 1 + excess ((false :: (bits l ++ [true]) ++ [true]).take n) := by
  unfold height
  rw [bits_len, show 2 * size t / 2 = size t by omega, hn, h]
  simp only [bits, List.nil_append, List.cons_append, List.append_assoc]
  rw [Nat.add_comm 1, List.take_succ_cons, take_more, excess, excess_app, balanced]
  simp

theorem begins_zero (t : Tree) (hp : 0 < size t) :
    ∃ xs, bits t = false :: xs := by
  induction t with
  | e => simp [size] at hp
  | p l r _ ir =>
    cases r with
    | e => exact ⟨_,rfl⟩
    | p x y =>
      obtain ⟨xs,hxs⟩ := ir (by simp [size])
      rw [bits,hxs]
      exact ⟨_,rfl⟩

theorem odd (b : Bool) (k : Nat) : a b (2*k+1) = 1 := by
  cases k with
  | zero => cases b <;> rfl
  | succ k =>
    rw [show 2*(k+1)+1 = 2*k+3 by omega]
    obtain ⟨l,r,ht,hl,hr⟩ := odd_shape b k
    unfold a
    rw [middle _ l r ht 0 (by rw [ht,bits_len]; simp [size,hl,hr]; omega)]
    rfl

theorem even (b : Bool) (k : Nat) :
    a b (2*k+2) = 2 ∨ a b (2*k+2) = 4 := by
  obtain ⟨l,r,ht,hl,hr⟩ := even_shape b k
  unfold a
  rw [middle _ l r ht 3 (by rw [ht,bits_len]; simp [size,hl,hr]; omega)]
  obtain ⟨xs,hxs⟩ := begins_zero l (by omega)
  rw [hxs]
  cases xs with
  | nil => left; rfl
  | cons bit rest =>
    cases bit
    · right; rfl
    · left; rfl

def A402822 := a false
def A402823 := a true

theorem characterize (b : Bool) (n : Nat) (hn : 0 < n) :
    (a b n = 1 ↔ n % 2 = 1) ∧ (n % 2 = 0 → a b n = 2 ∨ a b n = 4) := by
  by_cases h : n % 2 = 1
  · have ho := odd b (n/2)
    rw [show 2*(n/2)+1 = n by omega] at ho
    omega
  · have he := even b (n/2-1)
    rw [show 2*(n/2-1)+2 = n by omega] at he
    omega

theorem midpoint_ones (n : Nat) (hn : 0 < n) :
    (A402822 n = 1 ↔ n % 2 = 1) ∧ (A402823 n = 1 ↔ n % 2 = 1) :=
  ⟨(characterize false n hn).1, (characterize true n hn).1⟩


-- The every-other-even-index refinement.
def one := p e e
def J (t : Tree) := p t e
def K (t : Tree) := p e t
def G (t : Tree) := fork (J (fork t))
def B (t : Tree) := p one t

theorem fork_e : fork e = e := by rw [fork]; rfl
theorem fork_K (t : Tree) : fork (K t) = J (fork t) := by
  rw [fork]
  change p (fork t) (fork e) = _
  rw [fork_e]; rfl
theorem fork_B (t : Tree) : fork (B t) = K (J (fork t)) := by
  rw [fork]
  change p (fork e) (fork (K t)) = _
  rw [fork_e,fork_K]; rfl
theorem fork_JK (t : Tree) : fork (J (K t)) = K (fork (J t)) := by
  rw [fork]
  change p (fork e) (fork (J t)) = _
  rw [fork_e]; rfl
theorem fork_JJ (t : Tree) (ht : t ≠ e) :
    fork (J (J t)) = B (fork t) := by
  cases t with
  | e => contradiction
  | p x y =>
    rw [fork]
    change p (fork (K e)) (fork (p x y)) = _
    rw [fork_K, fork_e]
    rfl

theorem fork_ne (t : Tree) (ht : t ≠ e) : fork t ≠ e := by
  intro h
  have hx := fork_size t
  rw [h] at hx
  cases t <;> simp_all [size]

theorem G_B (t : Tree) (ht : t ≠ e) :
    G (B t) = K (B (fork (fork t))) := by
  unfold G
  rw [fork_B, fork_JK, fork_JJ _ (fork_ne _ ht)]

theorem G_KB (t : Tree) : G (K (B t)) = B (J (G t)) := by
  unfold G
  rw [fork_K, fork_B, fork_JJ _ (by simp [K]), fork_K]

def slot (b : Bool) (n : Nat) (l : Tree) := ∃ r, path b n = p (p l r) e

theorem pair_step (b : Bool) (n : Nat) (hn : 0 < n) (l : Tree)
    (hne : l ≠ e) (hs : slot b n l) : slot b (n+2) (G l) := by
  obtain ⟨r,hr⟩ := hs
  cases n with
  | zero => omega
  | succ n =>
    rw [show n.succ+2 = n+1+2 by omega]
    unfold slot
    rw [path, path, hr]
    have up : ∀ x y : Tree, x ≠ e →
        step (p (p x y) e) = p (p (fork (J y)) (fork x)) e := by
      intro x y hx
      cases x with
      | e => contradiction
      | p u v => unfold step; rw [fork]; rfl
    rw [up l r hne, up _ _ (fork_ne _ (by simp [J]))]
    exact ⟨_, rfl⟩

theorem many_step (b : Bool) (n : Nat) (hn : 0 < n)
    (t : Tree) (ht : t ≠ e) (hs : slot b n (B t)) :
    slot b (n+4) (B (J (G (fork (fork t))))) := by
  have h := pair_step b n hn _ (by simp [B]) hs
  rw [G_B _ ht] at h
  have h' := pair_step b (n+2) (by omega) _ (by simp [K]) h
  rw [G_KB] at h'
  exact h'

theorem root1 (t : Tree) : fork (p e t) = p (fork t) e := fork_K t
theorem root2 (b r : Tree) : fork (p (p e b) r) = p e (fork (p b r)) := by
  rw [fork]
  change p (fork e) (fork (p b r)) = _
  rw [fork_e]
theorem root3 (x y b r : Tree) :
    fork (p (p (p x y) b) r) = p (fork (p b r)) (fork (p x y)) := by
  rw [fork]; rfl

theorem base_first : slot false 6 (B (K one)) := by
  simp [slot, path, start, B, K, one, step, root1, root2, root3, fork_e]

theorem base_second : slot true 4 (B one) := by
  simp [slot, path, start, B, one, step, root1, root2, root3, fork_e]

def ready (b : Bool) (n : Nat) : Prop :=
  ∃ t, t ≠ e ∧ slot b n (B t)

theorem ready_all (b : Bool) (n : Nat) (hn : 0 < n) (h : ready b n)
    (k : Nat) : ready b (4*k+n) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    obtain ⟨t,ht,hs⟩ := ih
    rw [show 4*(k+1)+n = 4*k+n+4 by omega]
    exact ⟨_, by simp [J], many_step b _ (by omega) _ ht hs⟩

theorem at_four (b : Bool) (k : Nat) (h : ready b (2*k+2)) :
    a b (2*k+2+4) = 4 := by
  obtain ⟨t,ht,hs⟩ := h
  obtain ⟨r,hr⟩ := many_step b _ (by omega) t ht hs
  have shape := even_shape b (k+2)
  rw [show 2*(k+2)+2 = 2*k+2+4 by omega] at shape
  obtain ⟨l,r',htree,hl',hr'⟩ := shape
  rw [hr] at htree
  simp only [Tree.p.injEq] at htree
  have hrsize : size r = k+2 := htree.1.2.symm ▸ hr'
  have hlsize : size (B (J (G (fork (fork t))))) = k+2+2 := htree.1.1.symm ▸ hl'
  unfold a
  rw [middle _ _ r hr 3 (by
    rw [hr,bits_len]
    simp only [size,hlsize,hrsize]
    omega)]
  have ng : G (fork (fork t)) ≠ e := fork_ne _ (by simp [J])
  cases hg : G (fork (fork t)) with
  | e => contradiction
  | p l' r' =>
    obtain ⟨xs,hx⟩ := begins_zero (p l' r') (by simp [size])
    unfold B J
    rw [bits,bits,hx]
    rfl

theorem fourth_positions (k : Nat) :
    A402822 (4*k+10) = 4 ∧ A402823 (4*k+8) = 4 := by
  have h := ready_all false 6 (by omega) ⟨_,by simp [K],base_first⟩ k
  have g := ready_all true 4 (by omega) ⟨_,by simp [one],base_second⟩ k
  rw [show 4*k+6 = 2*(2*k+2)+2 by omega] at h
  rw [show 4*k+4 = 2*(2*k+1)+2 by omega] at g
  rw [show 4*k+10 = 2*(2*k+2)+2+4 by omega,
      show 4*k+8 = 2*(2*k+1)+2+4 by omega]
  exact ⟨at_four false _ h, at_four true _ g⟩

#print axioms Midpoint.midpoint_ones
#print axioms Midpoint.even
#print axioms Midpoint.exchange
#print axioms Midpoint.fourth_positions
end Midpoint
