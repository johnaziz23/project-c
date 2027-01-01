prelude
import Init.Data.List.Pairwise
import Init.Omega

namespace Zugzwang
inductive Game where
  | mk (left right : List Game)
open Game

def L : Game → List Game | mk a _ => a
def R : Game → List Game | mk _ b => b

theorem smallL {x y : Game} (h : x ∈ L y) : sizeOf x < sizeOf y := by
  cases y
  have := List.sizeOf_lt_of_mem h
  simp [L] at this
  simp
  omega

theorem smallR {x y : Game} (h : x ∈ R y) : sizeOf x < sizeOf y := by
  cases y
  have := List.sizeOf_lt_of_mem h
  simp [R] at this
  simp
  omega

-- x ≤ y: Right wins playing second in x − y.
def le (x y : Game) : Prop :=
  (∀ a, a ∈ L x → ¬ le y a) ∧ (∀ b, b ∈ R y → ¬ le b x)
termination_by sizeOf x + sizeOf y
decreasing_by
  · have := smallL (by assumption : a ∈ L x); omega
  · have := smallR (by assumption : b ∈ R y); omega

infix:50 " ≼ " => le
def Eqv (x y : Game) : Prop := x ≼ y ∧ y ≼ x
def lt (x y : Game) : Prop := x ≼ y ∧ ¬ y ≼ x
infix:50 " ≺ " => lt

theorem left {x y a : Game} (h : x ≼ y) (e : a ∈ L x) : ¬ y ≼ a := by
  rw [le] at h
  exact h.1 a e

theorem right {x y b : Game} (h : x ≼ y) (e : b ∈ R y) : ¬ b ≼ x := by
  rw [le] at h
  exact h.2 b e

theorem refl (x : Game) : x ≼ x := by
  rw [le]
  exact ⟨fun a ha h => left h ha (refl a), fun b hb h => right h hb (refl b)⟩
termination_by sizeOf x
decreasing_by
  · exact smallL ha
  · exact smallR hb

theorem trans {x y z : Game} (h : x ≼ y) (k : y ≼ z) : x ≼ z := by
  rw [le]
  constructor
  · intro a ha e
    exact left h ha (trans k e)
  · intro b hb e
    exact right k hb (trans e h)
termination_by sizeOf x + sizeOf y + sizeOf z
decreasing_by
  · have := smallL ha; omega
  · have := smallR hb; omega

theorem move {x y : Game} (h : ¬ x ≼ y) :
    (∃ a, a ∈ L x ∧ y ≼ a) ∨ (∃ b, b ∈ R y ∧ b ≼ x) := by
  apply Classical.byContradiction
  intro hn
  apply h
  rw [le]
  exact ⟨fun a ha e => hn (.inl ⟨a,ha,e⟩), fun b hb e => hn (.inr ⟨b,hb,e⟩)⟩

-- Depth-bounded enumeration, including the root.
def positions : Nat → Game → List Game
  | 0, x => [x]
  | n+1, x => x :: ((L x ++ R x).flatMap (positions n))

theorem root (n) (x) : x ∈ positions n x := by cases n <;> simp [positions]

theorem viaL {x a t : Game} {n} (e : a ∈ L x) (u : t ∈ positions n a) :
    t ∈ positions (n+1) x := by
  exact List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨a,List.mem_append.mpr (.inl e),u⟩))

theorem viaR {x a t : Game} {n} (e : a ∈ R x) (u : t ∈ positions n a) :
    t ∈ positions (n+1) x := by
  exact List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨a,List.mem_append.mpr (.inr e),u⟩))

-- Weak inequalities at the root alone suffice.
def Weak (g : Game) : Prop :=
  (∀ a, a ∈ L g → a ≼ g) ∧ (∀ b, b ∈ R g → g ≼ b)

theorem upper {g d : Game} (w : Weak g) (lo : ∀ a, a ∈ L d → a ≺ g)
    (n : Nat) (x : Game) (hn : sizeOf x ≤ n) (h : g ≼ x) (bad : ¬ d ≼ x) :
    ∃ t, t ∈ positions n x ∧ Eqv t d := by
  obtain ⟨b,hb,e⟩ : ∃ b, b ∈ R x ∧ b ≼ d := by
    rcases move bad with ⟨a,ha,f⟩ | r
    · exact False.elim ((lo a ha).2 (trans h f))
    · exact r
  have sb := smallR hb
  cases n with
  | zero => omega
  | succ m =>
    have nb : sizeOf b ≤ m := by omega
    by_cases f : d ≼ b
    · exact ⟨b,viaR hb (root m b),e,f⟩
    by_cases k : g ≼ b
    · obtain ⟨t,u,v⟩ := upper w lo m b nb k f
      exact ⟨t,viaR hb u,v⟩
    rcases move (right h hb) with ⟨a,ha,r⟩ | ⟨c,hc,r⟩
    · have sa := smallL ha
      cases m with
      | zero => omega
      | succ p =>
        obtain ⟨t,u,v⟩ := upper w lo p a (by omega) r (left e ha)
        exact ⟨t,viaR hb (viaL ha u),v⟩
    · exact False.elim (k (trans (w.2 c hc) r))
termination_by n

theorem lower {g d : Game} (w : Weak g) (hi : ∀ b, b ∈ R d → g ≺ b)
    (n : Nat) (x : Game) (hn : sizeOf x ≤ n) (h : x ≼ g) (bad : ¬ x ≼ d) :
    ∃ t, t ∈ positions n x ∧ Eqv t d := by
  obtain ⟨a,ha,e⟩ : ∃ a, a ∈ L x ∧ d ≼ a := by
    rcases move bad with l | ⟨b,hb,f⟩
    · exact l
    · exact False.elim ((hi b hb).2 (trans f h))
  have sa := smallL ha
  cases n with
  | zero => omega
  | succ m =>
    have na : sizeOf a ≤ m := by omega
    by_cases f : a ≼ d
    · exact ⟨a,viaL ha (root m a),f,e⟩
    by_cases k : a ≼ g
    · obtain ⟨t,u,v⟩ := lower w hi m a na k f
      exact ⟨t,viaL ha u,v⟩
    rcases move (left h ha) with ⟨c,hc,r⟩ | ⟨b,hb,r⟩
    · exact False.elim (k (trans r (w.1 c hc)))
    · have sb := smallR hb
      cases m with
      | zero => omega
      | succ p =>
        obtain ⟨t,u,v⟩ := lower w hi p b (by omega) r (right e hb)
        exact ⟨t,viaL ha (viaR hb u),v⟩
termination_by n

-- Canonical dyadic games. Rep x m k reads x as m / 2^k.
-- The scale rule changes the label but not the game.
inductive Rep : Game → Int → Nat → Prop
  | zero : Rep (mk [] []) 0 0
  | pos {x m} : Rep x m 0 → 0 ≤ m → Rep (mk [x] []) (m+1) 0
  | neg {x m} : Rep x m 0 → m ≤ 0 → Rep (mk [] [x]) (m-1) 0
  | scale {x m k} : Rep x m k → Rep x (2*m) (k+1)
  | mid {x y m k} : Rep x m k → Rep y (m+1) k → Rep (mk [x] [y]) (2*m+1) (k+1)

inductive Gap : List Game → List Game → Prop
  | all : Gap [] []
  | above {x m} : Rep x m 0 → 0 ≤ m → Gap [x] []
  | below {x m} : Rep x m 0 → m ≤ 0 → Gap [] [x]
  | unit {x y m k} : Rep x m k → Rep y (m+1) k → Gap [x] [y]

theorem split {l r} (s : Gap l r) :
    (∃ m k, Rep (mk l r) m k) ∧ Gap [mk l r] r ∧ Gap l [mk l r] := by
  cases s with
  | all => exact ⟨⟨0,0,.zero⟩,.above .zero (by omega),.below .zero (by omega)⟩
  | above a h =>
    have d := Rep.pos a h
    exact ⟨⟨_,_,d⟩,.above d (by omega),.unit a d⟩
  | @below x m b h =>
    have d := Rep.neg b h
    have e : Rep x (m-1+1) 0 := by rw [show m-1+1 = m by omega]; exact b
    exact ⟨⟨_,_,d⟩,.unit d e,.below d (by omega)⟩
  | @unit x y m k a b =>
    have d := Rep.mid a b
    have e : Rep y (2*m+1+1) (k+1) := by
      rw [show 2*m+1+1 = 2*(m+1) by omega]; exact .scale b
    exact ⟨⟨_,_,d⟩,.unit d e,.unit (.scale a) d⟩

def Inside (l r : List Game) (x : Game) : Prop :=
  (∀ a, a ∈ l → a ≺ x) ∧ (∀ b, b ∈ r → x ≺ b)

def Ends (l r : List Game) : Prop :=
  (∀ a, a ∈ l → Weak a) ∧ (∀ b, b ∈ r → Weak b)

theorem pivot {l r g} (e : Ends l r) (i : Inside l r g) :
    Inside l r (mk l r) := by
  constructor
  · intro a ha
    have no := left (refl (mk l r)) (a := a) ha
    refine ⟨?_,no⟩
    rw [le]
    exact ⟨fun c hc h => no (trans h ((e.1 a ha).1 c hc)),
      fun b hb h => (i.1 a ha).2 (trans (i.2 b hb).1 h)⟩
  · intro b hb
    have no := right (refl (mk l r)) (b := b) hb
    refine ⟨?_,no⟩
    rw [le]
    exact ⟨fun a ha h => (i.2 b hb).2 (trans h (i.1 a ha).1),
      fun c hc h => no (trans ((e.2 b hb).2 c hc) h)⟩

theorem retained {l r x t} (i : Inside l r x) (e : Eqv t x) : Inside l r t :=
  ⟨fun a ha => ⟨trans (i.1 a ha).1 e.2, fun h => (i.1 a ha).2 (trans e.2 h)⟩,
   fun b hb => ⟨trans e.1 (i.2 b hb).1, fun h => (i.2 b hb).2 (trans h e.1)⟩⟩

theorem comparable {g l r} (w : Weak g) (i : Inside l r g) :
    Eqv g (mk l r) ∨ mk l r ≺ g ∨ g ≺ mk l r := by
  by_cases h : g ≼ mk l r
  · by_cases k : mk l r ≼ g
    · exact .inl ⟨h,k⟩
    · exact .inr (.inr ⟨h,k⟩)
  · rcases move h with ⟨a,ha,f⟩ | ⟨b,hb,f⟩
    · exact .inr (.inl ⟨trans f (w.1 a ha),h⟩)
    · exact False.elim ((i.2 b hb).2 f)

def Covers (g : Game) (l r s : List Game) : Prop :=
  ∀ t, t ∈ positions (sizeOf g) g → Inside l r t → t ∈ s

theorem discard {g l r s u v d} (cov : Covers g l r s)
    (p : Inside l r d) (hit : ∃ t, t ∈ positions (sizeOf g) g ∧ Eqv t d)
    (child : ∀ t, Inside u v t → Inside l r t ∧ ¬ Eqv t d) :
    ∃ z, z.length < s.length ∧ Covers g u v z := by
  obtain ⟨t,ht,eq⟩ := hit
  obtain ⟨a,b,rfl⟩ := List.append_of_mem (cov t ht (retained p eq))
  refine ⟨a ++ b, by simp; omega, ?_⟩
  intro x hx i
  obtain ⟨j,k⟩ := child x i
  have mem := cov x hx j
  simp only [List.mem_append,List.mem_cons] at mem
  rcases mem with l | rfl | r
  · exact List.mem_append.mpr (.inl l)
  · exact False.elim (k eq)
  · exact List.mem_append.mpr (.inr r)

theorem search {g : Game} (w : Weak g) {l r} (gap : Gap l r) (e : Ends l r)
    (i : Inside l r g) (s : List Game) (cov : Covers g l r s) :
    ∃ d m k, Rep d m k ∧ Eqv g d := by
  obtain ⟨⟨m,k,cert⟩,up,dn⟩ := split gap
  have p := pivot e i
  have wd : Weak (mk l r) := ⟨fun a ha => (p.1 a ha).1, fun b hb => (p.2 b hb).1⟩
  have one : ∀ a, a ∈ [mk l r] → Weak a := by
    intro a ha; simp at ha; exact ha.symm ▸ wd
  rcases comparable w i with done | h | h
  · exact ⟨_,m,k,cert,done⟩
  · have hit := lower (d := mk l r) w i.2 (sizeOf g) g (Nat.le_refl _) (refl g) h.2
    have sub : ∀ t, Inside [mk l r] r t → Inside l r t ∧ ¬ Eqv t (mk l r) := by
      intro t j
      have b := j.1 (mk l r) (by simp)
      exact ⟨⟨fun a ha => ⟨trans (p.1 a ha).1 b.1,
        fun f => b.2 (trans f (p.1 a ha).1)⟩,j.2⟩, fun f => b.2 f.1⟩
    obtain ⟨z,hz,c⟩ := discard cov p hit sub
    have j : Inside [mk l r] r g := ⟨by simpa using h,i.2⟩
    exact search w up ⟨one,e.2⟩ j z c
  · have hit := upper (d := mk l r) w i.1 (sizeOf g) g (Nat.le_refl _) (refl g) h.2
    have sub : ∀ t, Inside l [mk l r] t → Inside l r t ∧ ¬ Eqv t (mk l r) := by
      intro t j
      have a := j.2 (mk l r) (by simp)
      exact ⟨⟨j.1,fun b hb => ⟨trans a.1 (p.2 b hb).1,
        fun f => a.2 (trans (p.2 b hb).1 f)⟩⟩, fun f => a.2 f.2⟩
    obtain ⟨z,hz,c⟩ := discard cov p hit sub
    have j : Inside l [mk l r] g := ⟨i.1,by simpa using h⟩
    exact search w dn ⟨e.1,one⟩ j z c
termination_by s.length

theorem weak_zugzwang (g : Game) (hL : ∀ a, a ∈ L g → a ≺ g)
    (hR : ∀ b, b ∈ R g → g ≺ b) :
    ∃ d m k, Rep d m k ∧ Eqv g d :=
  search ⟨fun a ha => (hL a ha).1,fun b hb => (hR b hb).1⟩ .all
    (by simp [Ends]) (by simp [Inside]) (positions (sizeOf g) g) (fun _ h _ => h)


-- Direct normal play in a disjunctive sum x + z.
-- true: Right wins going second; false: Left wins going second.
def second (x z : Game) (rightSecond : Bool) : Prop :=
  if rightSecond then
    (∀ a, a ∈ L x → ¬ second a z false) ∧ (∀ b, b ∈ L z → ¬ second x b false)
  else
    (∀ a, a ∈ R x → ¬ second a z true) ∧ (∀ b, b ∈ R z → ¬ second x b true)
termination_by sizeOf x + sizeOf z
decreasing_by
  · have := smallL (by assumption : a ∈ L x); omega
  · have := smallL (by assumption : b ∈ L z); omega
  · have := smallR (by assumption : a ∈ R x); omega
  · have := smallR (by assumption : b ∈ R z); omega

def neg : Game → Game
  | mk a b => mk (b.map neg) (a.map neg)

theorem negL (z : Game) : L (neg z) = (R z).map neg := by cases z; simp [neg,L,R]
theorem negR (z : Game) : R (neg z) = (L z).map neg := by cases z; simp [neg,L,R]

theorem invol (x : Game) : neg (neg x) = x := by
  cases x with
  | mk a b =>
    simp only [neg,List.map_map]
    congr 1
    · exact List.map_congr_left (fun t ht => invol t) |>.trans (List.map_id _)
    · exact List.map_congr_left (fun t ht => invol t) |>.trans (List.map_id _)
termination_by sizeOf x
decreasing_by all_goals have := List.sizeOf_lt_of_mem ht; simp; omega

theorem play (x z : Game) :
    (second x z true ↔ x ≼ neg z) ∧ (second x z false ↔ neg z ≼ x) := by
  constructor
  · rw [second,le,negR]
    simp only [if_true,List.mem_map]
    constructor
    · intro h
      refine ⟨fun a e => mt (play a z).2.mpr (h.1 a e), ?_⟩
      rintro _ ⟨b,e,rfl⟩
      exact mt (play x b).2.mpr (h.2 b e)
    · intro h
      exact ⟨fun a e => mt (play a z).2.mp (h.1 a e),
        fun b e => mt (play x b).2.mp (h.2 _ ⟨b,e,rfl⟩)⟩
  · rw [second,le,negL]
    simp only [Bool.false_eq_true,if_false,List.mem_map]
    constructor
    · intro h
      refine ⟨?_,fun a e => mt (play a z).1.mpr (h.1 a e)⟩
      rintro _ ⟨b,e,rfl⟩
      exact mt (play x b).1.mpr (h.2 b e)
    · intro h
      exact ⟨fun a e => mt (play a z).1.mp (h.2 a e),
        fun b e => mt (play x b).1.mp (h.1 _ ⟨b,e,rfl⟩)⟩
termination_by sizeOf x + sizeOf z
decreasing_by
  all_goals first | (have := smallL e; omega) | (have := smallR e; omega)

-- Definition 2.5: comparison of outcomes in every additive context.
def ContextLE (x y : Game) : Prop :=
  ∀ z, (second y z true → second x z true) ∧
       (second x z false → second y z false)
def ContextLT (x y : Game) : Prop := ContextLE x y ∧ ¬ ContextLE y x

theorem context (x y : Game) : ContextLE x y ↔ x ≼ y := by
  constructor
  · intro h
    have r : second y (neg y) true := (play _ _).1.mpr (by rw [invol]; exact refl y)
    have u := (play _ _).1.mp ((h (neg y)).1 r)
    rwa [invol] at u
  · intro h z
    exact ⟨fun r => (play _ _).1.mpr (trans h ((play _ _).1.mp r)),
           fun l => (play _ _).2.mpr (trans ((play _ _).2.mp l) h)⟩

theorem conjecture_6_6 (g : Game) (hL : ∀ a, a ∈ L g → ContextLT a g)
    (hR : ∀ b, b ∈ R g → ContextLT g b) :
    ∃ (d : Game) (m : Int) (k : Nat), Rep d m k ∧
      ∀ z turn, second g z turn ↔ second d z turn := by
  simp only [ContextLT,context] at hL hR
  obtain ⟨d,m,k,cert,f,b⟩ := weak_zugzwang g hL hR
  refine ⟨d,m,k,cert,?_⟩
  intro z turn
  have u := (context _ _).mpr f z
  have v := (context _ _).mpr b z
  cases turn
  · exact ⟨u.2,v.2⟩
  · exact ⟨v.1,u.1⟩

#print axioms weak_zugzwang
#print axioms upper
#print axioms lower
#print axioms conjecture_6_6
end Zugzwang
