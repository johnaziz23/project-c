prelude
import Triangle
import Init.Data.List.FinRange

namespace Clique
open Classical
variable {n : Nat}

-- A finite simple graph on 0,...,n-1: only the strict upper triangle is read.
abbrev Graph (n : Nat) := Fin n → Fin n → Prop
structure Edge (G : Graph n) where
  lo : Fin n
  hi : Fin n
  lt : lo < hi
  present : G lo hi

-- Exactly the 2-simplices of the clique complex, indexed in increasing
-- vertex order. The three edges are (i,j), (j,k), (i,k), i<j<k.
structure Face (G : Graph n) where
  a : Edge G
  b : Edge G
  c : Edge G
  middle : a.hi = b.lo
  first : a.lo = c.lo
  last : b.hi = c.hi

variable {G : Graph n}
inductive Around (t : Face G) : Edge G → Edge G → Edge G → Prop where
  | start : Around t t.a t.b t.c
  | swap {a b c} : Around t a b c → Around t b a c
  | cycle {a b c} : Around t a b c → Around t c b a

theorem distinct {t : Face G} {a b c} (w : Around t a b c) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  induction w with
  | start =>
    have h := t.a.lt
    have k := t.b.lt
    have := t.middle
    have := t.first
    have := t.last
    exact ⟨fun e => by have := congrArg Edge.lo e; omega,
      fun e => by have := congrArg Edge.hi e; omega,
      fun e => by have := congrArg Edge.lo e; omega⟩
  | swap _ h => exact ⟨Ne.symm h.1,h.2.2,h.2.1⟩
  | cycle _ h => exact ⟨Ne.symm h.2.2,Ne.symm h.2.1,Ne.symm h.1⟩

noncomputable def edgeList (G : Graph n) : List (Edge G) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).filterMap fun j =>
      if h : i < j ∧ G i j then some ⟨i,j,h.1,h.2⟩ else none

noncomputable def complex (G : Graph n) : Triangle.System (Edge G) where
  edges := edgeList G
  all := by
    rintro ⟨i,j,h,p⟩
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_filterMap.mpr
      ⟨j,List.mem_finRange _,by simp [h,p]⟩⟩
  tri a b c := ∃ t, Around t a b c
  left := by rintro _ _ _ ⟨t,w⟩; exact ⟨t,w.swap⟩
  right := by rintro _ _ _ ⟨t,w⟩; exact ⟨t,w.cycle⟩
  distinct := by rintro _ _ _ ⟨_,w⟩; exact distinct w

abbrev Subgraph (G : Graph n) := Edge G → Prop

-- The transpose of the edge-by-triangle boundary matrix over F₂.
-- A column has precisely the three indicated 1s, and addition is XOR.
def coboundary (x : Edge G → Bool) (t : Face G) : Bool :=
  (x t.a ^^ x t.b) ^^ x t.c

def Cotree (s : Subgraph G) : Prop :=
  ∀ x : Edge G → Bool, (∀ e, x e = true → s e) →
    (∀ t, coboundary x t = false) → ∀ e, x e = false

theorem permute (x : Edge G → Bool) {t : Face G} {a b c} (w : Around t a b c) :
    (x a ^^ x b ^^ x c) = coboundary x t := by
  induction w with
  | start => rfl
  | swap _ h => exact (congrArg (fun z => z ^^ _) (Bool.xor_comm _ _)).trans h
  | cycle _ h =>
    have rev (u v w : Bool) : (u ^^ v ^^ w) = (w ^^ v ^^ u) := by
      cases u <;> cases v <;> cases w <;> rfl
    exact (rev _ _ _).trans h

theorem bits (p q r : Bool) : (p ^^ q ^^ r) = false ↔
    (p = true ↔ ((q = true ∧ ¬r = true) ∨ (¬q = true ∧ r = true))) := by
  cases p <;> cases q <;> cases r <;> decide

theorem kernel (x : Edge G → Bool) :
    (∀ t, coboundary x t = false) ↔ Triangle.even (complex G) (fun e => x e = true) := by
  constructor
  · rintro h a b c ⟨t,w⟩
    exact (bits _ _ _).mp ((permute x w).trans (h t))
  · intro h t
    exact (bits _ _ _).mpr (h _ _ _ ⟨t,.start⟩)

theorem independence (s : Subgraph G) : Cotree s ↔ Triangle.cotree (complex G) s := by
  constructor
  · rintro h r sub ⟨e,he⟩ even
    let x (a : Edge G) := decide (r a)
    have eq : (fun a => x a = true) = r := funext fun a => propext (by simp [x])
    have z := h x (fun a ha => sub a (by simpa [x] using ha))
      ((kernel x).mpr (by rw [eq];exact even)) e
    simp [x,he] at z
  · intro h x sub zero e
    exact Bool.eq_false_iff.mpr fun he => h (fun a => x a = true) sub ⟨e,he⟩ ((kernel x).mp zero)

-- Every used triangle has all its boundary edges present. A relative
-- cocollapse adjoins a fresh triangle together with its one missing edge.
def Full (s : Subgraph G) (t : Face G) : Prop := ¬s t.a ∧ ¬s t.b ∧ ¬s t.c

theorem faceEdges (s : Subgraph G) {t : Face G} {a b c} (w : Around t a b c) :
    Full s t ↔ ¬s a ∧ ¬s b ∧ ¬s c := by
  induction w with
  | start => rfl
  | swap _ h => rw [h]; exact ⟨fun k => ⟨k.2.1,k.1,k.2.2⟩,fun k => ⟨k.2.1,k.1,k.2.2⟩⟩
  | cycle _ h => rw [h]; exact ⟨fun k => ⟨k.2.2,k.2.1,k.1⟩,fun k => ⟨k.2.2,k.2.1,k.1⟩⟩

inductive Finish : Subgraph G → (Face G → Prop) → Prop
  | done {s u} : (∀ e, ¬s e) → Finish s u
  | step {s u a b c t} : Around t a b c → ¬u t → s a → ¬s b → ¬s c →
      Finish (Triangle.erase s a) (fun f => u f ∨ f = t) → Finish s u

def Cocollapsible (s : Subgraph G) := Finish s (fun _ => False)

theorem collapse (s : Subgraph G) :
    Cocollapsible s ↔ Triangle.Clears (complex G) s := by
  constructor
  · intro h
    have proj {r : Subgraph G} {u} (k : Finish r u) : Triangle.Clears (complex G) r := by
      induction k with
      | done d => exact .done (fun ⟨e,he⟩ => d e he)
      | step w _ ha hb hc _ ih => exact .supply ⟨_,w⟩ ha hb hc ih
    exact proj h
  · intro h
    suffices ∀ u, (∀ t, u t → Full s t) → Finish s u from this _ (fun _ h => False.elim h)
    induction h with
    | done d => exact fun _ _ => .done (fun e he => d ⟨e,he⟩)
    | @supply a b c r w ha hb hc _ ih =>
      intro u cover
      obtain ⟨t,ht⟩ := w
      have fresh : ¬u t := fun v => ((faceEdges r ht).mp (cover t v)).1 ha
      refine .step ht fresh ha hb hc (ih _ ?_)
      rintro f (old|rfl)
      · obtain ⟨i,j,k⟩ := cover f old
        exact ⟨fun h => i h.1,fun h => j h.1,fun h => k h.1⟩
      · exact (faceEdges _ ht).mpr ⟨fun h => h.2 rfl,fun h => hb h.1,fun h => hc h.1⟩

-- A spanning subgraph is specified by its present edges H.
def Closed (H : Subgraph G) : Prop :=
  ∀ (t : Face G) a b c, Around t a b c → H b → H c → H a

def MaximalProper (H : Subgraph G) : Prop :=
  (∃ e, ¬H e) ∧ Closed H ∧
    ∀ K : Subgraph G, (∀ e, H e → K e) → (∃ e, ¬K e) → Closed K → ∀ e, K e → H e

def Hits (H : Subgraph G) := ∀ t : Face G, H t.a ∨ H t.b ∨ H t.c
def comp (s : Subgraph G) : Subgraph G := fun a => ¬ s a

theorem twice (s : Subgraph G) : comp (comp s) = s :=
  funext fun _ => propext Classical.not_not

theorem closed_iff (H : Subgraph G) :
    Closed H ↔ ¬Triangle.free (complex G) (comp H) := by
  constructor
  · rintro h ⟨a,b,c,⟨t,w⟩,i,j,k⟩
    exact i (h t a b c w (byContradiction j) (byContradiction k))
  · intro h t a b c w j k
    exact byContradiction fun i => h ⟨a,b,c,⟨t,w⟩,i,fun u => u j,fun u => u k⟩

theorem max_iff (H : Subgraph G) :
    MaximalProper H ↔ Triangle.maximal (complex G) (comp H) := by
  constructor
  · rintro ⟨d,c,m⟩
    refine ⟨d,(closed_iff H).mp c,?_⟩
    intro r sub nonempty stop e miss
    have z := m (comp r) (fun a u v => sub a v u)
      (by obtain ⟨a,u⟩ := nonempty; exact ⟨a,fun w => w u⟩)
      ((closed_iff _).mpr (by rw [twice];exact stop))
    exact byContradiction fun h => miss (z e h)
  · rintro ⟨d,c,m⟩
    refine ⟨d,(closed_iff H).mpr c,?_⟩
    intro K sub nonempty closed e he
    have z := m (comp K) (fun a f u => f (sub a u)) nonempty ((closed_iff _).mp closed)
    exact byContradiction fun i => z e i he

theorem hit_iff (H : Subgraph G) :
    Hits H ↔ ¬Triangle.triple (complex G) (comp H) := by
  constructor
  · rintro h ⟨a,b,c,⟨t,w⟩,i,j,k⟩
    have f := (faceEdges H w).mpr ⟨i,j,k⟩
    exact (h t).elim f.1 (fun u => u.elim f.2.1 f.2.2)
  · intro h t
    exact byContradiction fun v => h ⟨t.a,t.b,t.c,⟨t,.start⟩,fun e => v (.inl e),
      fun e => v (.inr (.inl e)),fun e => v (.inr (.inr e))⟩

-- No connectivity, cycle-generation or chordality hypothesis.
theorem classification (G : Graph n) :
    (∀ s : Subgraph G, Cotree s → Cocollapsible s) ↔
    (∀ H : Subgraph G, MaximalProper H → Hits H) := by
  constructor
  · intro h H m
    apply (hit_iff H).mpr
    exact (Triangle.classification (complex G)).mp
      (fun s z => (collapse s).mp (h s ((independence s).mpr z))) _ ((max_iff H).mp m)
  · intro h s z
    apply (collapse s).mpr
    apply (Triangle.classification (complex G)).mpr _ s ((independence s).mp z)
    intro r m
    have mh := (max_iff (comp r)).mpr (by rw [twice]; exact m)
    have hh := (hit_iff _).mp (h _ mh)
    rwa [twice] at hh

#print axioms independence
#print axioms collapse
#print axioms classification
end Clique
