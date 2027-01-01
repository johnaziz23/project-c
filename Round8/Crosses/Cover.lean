prelude
import Init.Data.List.Pairwise
import Init.Omega

namespace Ret

theorem holes (n : Nat) (f : Nat → Nat)
    (bound : ∀ x, x ≤ n → f x < n)
    (inj : ∀ x y, x ≤ n → y ≤ n → f x = f y → x = y) : False := by
  induction n generalizing f with
  | zero => exact Nat.not_lt_zero _ (bound 0 (Nat.le_refl _))
  | succ n ih =>
    let g (i : Nat) := if f i = n then f (n+1) else f i
    have ne (i) (h : i ≤ n) : f i ≠ f (n+1) := by
      intro t
      have := inj i (n+1) (by omega) (by omega) t
      omega
    apply ih g
    · intro x h
      have l := bound x (by omega)
      have m := bound (n+1) (by omega)
      have e := ne x h
      unfold g; split <;> omega
    intro x y a b eq
    have l := ne x a
    have m := ne y b
    apply inj x y (by omega) (by omega)
    unfold g at eq; split at eq <;> split at eq <;> omega

theorem misses (M N) (lt : M < N) (r : Nat → Nat → Prop)
    (unique : ∀ x y z, x < N → y < N → r x z → r y z → x = y) :
    ∃ x, x < N ∧ ∀ z, z < M → ¬ r x z := by
  apply Classical.byContradiction
  intro no
  have available (x : Nat) : ∃ z, x ≤ M → z < M ∧ r x z := by
    by_cases p : x ≤ M
    · apply Classical.byContradiction
      intro bad
      exact no ⟨x,by omega,fun z b h => bad ⟨z,fun _ => ⟨b,h⟩⟩⟩
    exact ⟨0,fun h => (p h).elim⟩
  let f := fun x => Classical.choose (available x)
  have spec (x) (h : x ≤ M) : f x < M ∧ r x (f x) :=
    Classical.choose_spec (available x) h
  apply holes M f (fun x h => (spec x h).1)
  intro x y a b eq
  apply unique x y (f x) (by omega) (by omega) (spec x a).2
  rw [eq]; exact (spec y b).2

variable {A B : Type}

def Cover (s : A → Prop) (n : Nat) : Prop :=
  ∃ r : Nat → A → Prop, (∀ j x y, r j x → r j y → x=y) ∧
    ∀ x, s x → ∃ j, j < n ∧ r j x

namespace Cover
variable {s t : A → Prop} {n m : Nat}

theorem mono (a : Cover s n) (b : n ≤ m) (c : ∀ x, t x → s x) : Cover t m := by
  obtain ⟨r,d,e⟩ := a
  refine ⟨r,d,?_⟩
  intro x h
  obtain ⟨j,k,w⟩ := e x (c x h)
  exact ⟨j,by omega,w⟩

theorem raise (a : Cover s n) (b : n ≤ m) : Cover s m := a.mono b (fun _ h => h)

theorem one (x : A) (h : ∀ y, s y → y=x) : Cover s 1 :=
  ⟨fun _ y => y=x,fun _ _ _ a b => a.trans b.symm,fun y z => ⟨0,by decide,h y z⟩⟩

theorem empty (h : ∀ x, ¬s x) : Cover s n :=
  ⟨fun _ _ => False,fun _ _ _ a _ => a.elim,fun x y => (h x y).elim⟩

theorem union (a : Cover s n) (b : Cover t m) : Cover (fun x => s x ∨ t x) (n+m) := by
  obtain ⟨r,d,e⟩ := a
  obtain ⟨p,u,v⟩ := b
  refine ⟨fun j x => (j<n ∧ r j x) ∨ (n≤j ∧ p (j-n) x),?_,?_⟩
  · intro j x y l k
    rcases l with l|l <;> rcases k with k|k
    · exact d _ _ _ l.2 k.2
    · omega
    · omega
    · exact u _ _ _ l.2 k.2
  intro x h
  rcases h with h|h
  · obtain ⟨j,h,z⟩ := e x h
    exact ⟨j,by omega,.inl ⟨h,z⟩⟩
  obtain ⟨j,h,z⟩ := v x h
  exact ⟨n+j,by omega,.inr ⟨by omega,by simpa using z⟩⟩

theorem branched {v : B → Prop} (a : Cover s n) (t : A → B → Prop)
    (b : ∀ x, s x → Cover (t x) m)
    (lift : ∀ y, v y → ∃ x, s x ∧ t x y) : Cover v (n*m) := by
  obtain ⟨r,d,e⟩ := a
  let p := fun (x : A) (h : s x) => Classical.choose (b x h)
  have spec := fun x h => Classical.choose_spec (b x h)
  refine ⟨fun k y => ∃ x, ∃ h : s x, ∃ i j, j<m ∧ k=j+m*i ∧ r i x ∧ p x h j y,?_,?_⟩
  · rintro k u v ⟨x,h,i,j,bj,kj,o,l⟩ ⟨y,g,t,z,bz,kz,f,w⟩
    have eq : i=t := by
      have c := congrArg (fun a => a/m) (kj.symm.trans kz)
      simp [Nat.add_mul_div_left,show 0<m by omega,Nat.div_eq_of_lt bj,Nat.div_eq_of_lt bz] at c
      exact c
    subst t
    have zj : j=z := by omega
    subst z
    have xy := d _ _ _ o f
    subst y
    exact (spec x h).1 _ _ _ l w
  intro y v
  obtain ⟨x,h,o⟩ := lift y v
  obtain ⟨i,bi,f⟩ := e x h
  obtain ⟨j,bj,w⟩ := (spec x h).2 y o
  refine ⟨j+m*i,?_,x,h,i,j,bj,rfl,f,w⟩
  have a := Nat.mul_le_mul_right m bi
  rw [Nat.succ_mul,Nat.mul_comm i m] at a
  omega

theorem index (n) : Cover (fun i => i < n) n :=
  ⟨fun i j => i=j,fun _ _ _ a b => a.symm.trans b,fun i h => ⟨i,h,rfl⟩⟩

theorem elem (l : List A) : Cover (fun x => x ∈ l) l.length := by
  induction l with
  | nil => exact empty (by simp)
  | cons x l ih =>
    have h : Cover (fun y => y=x) 1 := one x (fun _ j => j)
    exact (h.union ih).mono (by simp; omega) (by simp)

theorem image (a : Cover s n) (f : A → B) {v : B → Prop}
    (h : ∀ y, v y → ∃ x, s x ∧ f x=y) : Cover v n := by
  have p := a.branched (v:=v) (fun x y => f x=y)
    (fun x _ => one (f x) (fun _ j => j.symm)) h
  simpa using p

theorem avoid {s : Nat → Prop} (a : Cover s n) (b : n<m) : ∃ x, x<m ∧ ¬s x := by
  obtain ⟨r,d,e⟩ := a
  obtain ⟨x,f,h⟩ := misses _ _ b (fun y i => r i y) (fun _ _ _ _ _ => d _ _ _)
  refine ⟨x,f,fun j => ?_⟩
  obtain ⟨z,v,w⟩ := e x j
  exact h z v w
end Cover
end Ret
