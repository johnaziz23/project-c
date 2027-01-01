prelude
import Local

namespace Lac

def Width (a : Nat) : Prop := 23 ≤ a ∧ a ≤ 26

theorem zeros {a} (h : Width a) : off a 0 = 0 ∧ off a 1 = 1 ∧ off a 2 = 2 := by
  unfold Width at h
  have t : a = 23 ∨ a = 24 ∨ a = 25 ∨ a = 26 := by omega
  rcases t with rfl|rfl|rfl|rfl <;> decide

theorem tables {a} (h : Width a) : localTest a 0 = true ∧ syncTest a 0 = true := by
  unfold Width at h
  have t : a = 23 ∨ a = 24 ∨ a = 25 ∨ a = 26 := by omega
  rcases t with rfl|rfl|rfl|rfl
  · exact ⟨localTest_23,syncTest_23⟩
  · exact ⟨localTest_24,syncTest_24⟩
  · exact ⟨localTest_25,syncTest_25⟩
  · exact ⟨localTest_26,syncTest_26⟩

theorem aa {n f} (h : allN n f = true) {i} (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [allN,Bool.and_eq_true] at h
    by_cases k : i = m
    · exact k.symm ▸ h.1
    · exact ih h.2 (by omega)

theorem ee {n f} (h : anyN n f = true) : ∃ i, i < n ∧ f i = true := by
  induction n with
  | zero => simp [anyN] at h
  | succ m ih =>
    simp only [anyN,Bool.or_eq_true] at h
    rcases h with l|r
    · exact ⟨m,by omega,l⟩
    · obtain ⟨i,t,e⟩ := ih r
      exact ⟨i,by omega,e⟩

def rel (x y : Nat) := (y+3-x)%3

theorem shift {x a i} (hx : x < 3) (y : Nat) :
    rel x (letter a y i) = letter a (rel x y) i := by
  unfold letter rel; omega

theorem shift3 {x a b c i} (hx : x < 3) (y z : Nat) :
    rel x (three a b c x y z i) = three a b c 0 (rel x y) (rel x z) i := by
  unfold three
  have q : rel x x = 0 := by unfold rel; omega
  split
  · rw [shift hx,q]
  · split <;> exact shift hx _

theorem localFree {a b c x y z i d : Nat}
    (ha : Width a) (hb : Width b) (hc : Width c) (hx : x < 3) (hy : y < 3) (hz : z < 3)
    (xy : x ≠ y) (yz : y ≠ z) (hi : i < a) (hd : 0 < d) (last : i+d+d ≤ a+b+c)
    (sq : ∀ j, j < d → three a b c x y z (i+j) = three a b c x y z (i+d+j)) : False := by
  have h := (tables ha).1
  unfold Width at hb hc
  unfold localTest at h
  have t := aa (aa (aa (aa h (i := b-23) (by omega)) (i := c-23) (by omega))
    (i := rel x y) (Nat.mod_lt _ (by decide))) (i := rel x z) (Nat.mod_lt _ (by decide))
  have u : 0 ≠ rel x y := by unfold rel; omega
  have v : rel x y ≠ rel x z := by unfold rel; omega
  rw [show b-23+23=b by omega,show c-23+23=c by omega,
    show a+(b-23)+(c-23)+46=a+b+c by omega] at t
  simp only [Bool.or_eq_true,beq_iff_eq,u,v,false_or] at t
  unfold sqTest at t
  have r := aa t (i := d-1) (by omega)
  rw [show d-1+1=d by omega] at r
  obtain ⟨j,hj,e⟩ := ee (aa r (i := i) (by omega))
  have k := congrArg (rel x) (sq j hj)
  rw [shift3 hx,shift3 hx] at k
  simp [k] at e

theorem synced {a b c x y z i : Nat}
    (ha : Width a) (hb : Width b) (hc : Width c) (hx : x < 3) (hy : y < 3)
    (xy : x ≠ y) (hi : i < a)
    (same : ∀ j, j < c → i+j < a+b →
      three a b 23 x y 0 (i+j) = letter c z j) : i = 0 ∧ c = a := by
  have h := (tables ha).2
  unfold Width at hb hc
  unfold syncTest at h
  have t := aa (aa h (i := b-23) (by omega)) (i := rel x y) (Nat.mod_lt _ (by decide))
  have u : 0 ≠ rel x y := by unfold rel; omega
  simp only [Bool.or_eq_true,beq_iff_eq,u,false_or] at t
  have s := aa (aa (aa t hi) (i := c-23) (by omega)) (i := rel x z) (Nat.mod_lt _ (by decide))
  rw [show b-23+23=b by omega,show c-23+23=c by omega] at s
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at s
  rcases s with l|r
  · exact l
  · obtain ⟨j,hj,e⟩ := ee r
    have f : j < c ∧ j < a+b-i := by omega
    have k := congrArg (rel x) (same j f.1 (by omega))
    rw [shift3 hx,shift hx] at k
    unfold three at k e
    rw [if_pos (show i+j < a+b by omega)] at k e
    simp [k] at e

end Lac
