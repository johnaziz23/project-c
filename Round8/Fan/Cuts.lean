prelude
import Init.Data.Rat.Lemmas
import Init.Omega

namespace CutLine
open Classical

theorem trans {p q r : Rat} (a : p < q) (b : q < r) : p < r := by
  apply byContradiction
  intro c
  exact (Rat.not_lt.mpr (Rat.le_trans (Rat.le_of_lt b) (Rat.not_lt.mp c))) a

theorem addStrict {p q : Rat} (a : p < q) (t : Rat) : p+t < q+t := by
  apply byContradiction
  intro c
  exact (Rat.not_lt.mpr (Rat.add_le_add_right.mp (Rat.not_lt.mp c))) a

theorem between {p q : Rat} (h : p < q) : ∃ u : Rat, p < u ∧ u < q := by
  have h01 : (0:Rat) < 1 := by decide
  have pos : (0:Rat) < 1+1 := trans h01 (by
    simpa only [Rat.zero_add] using addStrict h01 1)
  refine ⟨(p+q)/(1+1),(Rat.lt_div_iff pos).mpr ?_,(Rat.div_lt_iff pos).mpr ?_⟩
  · rw [Rat.mul_add,Rat.mul_one,Rat.add_comm p q]
    exact addStrict h p
  · rw [Rat.mul_add,Rat.mul_one]
    exact addStrict h q

-- The real line via nonempty proper downward closed subsets of the
-- rationals without a greatest element (Dedekind lower cuts).
structure Real where
  lower : Rat → Prop
  inhabited : ∃ p, lower p
  proper : ∃ p, ¬lower p
  down : ∀ {p q}, p < q → lower q → lower p
  rounded : ∀ {p}, lower p → ∃ q, p < q ∧ lower q

def embed (q : Rat) : Real where
  lower p := p < q
  inhabited := ⟨(-1)+q, by simpa only [Rat.zero_add] using addStrict (by decide : (-1:Rat)<0) q⟩
  proper := ⟨q,Rat.lt_irrefl⟩
  down h k := trans h k
  rounded h := between h

def Above (q : Rat) (x : Real) : Prop := x.lower q
def Below (x : Real) (q : Rat) : Prop := ∃ u : Rat, u < q ∧ ¬ x.lower u
def Le (x y : Real) := ∀ q, x.lower q → y.lower q

theorem below_embed {p q : Rat} : Below (embed p) q ↔ p < q := by
  constructor
  · rintro ⟨u,h,k⟩
    exact byContradiction fun a => k (by
      change u < p
      exact byContradiction fun b =>
        Rat.not_lt.mpr (Rat.le_trans (Rat.not_lt.mp a) (Rat.not_lt.mp b)) h)
  · intro h
    exact ⟨p,h,Rat.lt_irrefl⟩

theorem notZero {p : Rat} (hp : 0 < p) : embed p ≠ embed 0 := by
  intro h
  have a : (embed p).lower 0 := hp
  rw [h] at a
  exact Rat.lt_irrefl a

-- The usual open-interval basis of the real line with rational endpoints.
def Open (V : Real → Prop) : Prop :=
  ∀ x, V x → ∃ p q : Rat, Above p x ∧ Below x q ∧
    ∀ y, Above p y → Below y q → V y

def weight (i : Nat) : Rat := 1 / ((i+1 : Nat) : Rat)

theorem positive (i) : 0 < weight i := by
  have p : 0 < ((i+1 : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
  apply (Rat.lt_div_iff p).mpr
  rw [Rat.zero_mul]
  decide

theorem small (q : Rat) (hq : 0 < q) : ∃ n, ∀ i : Nat, n ≤ i → weight i < q := by
  refine ⟨(1/q).floor.toNat,?_⟩
  intro i hi
  have b : (1/q).floor < ((i+1 : Nat) : Int) := by omega
  have k : (1:Rat)/q < ((i+1 : Nat) : Rat) := Rat.floor_lt_iff.mp b
  exact (Rat.div_lt_iff (Rat.natCast_pos.mpr (by omega : 0 < i+1))).mpr
    ((Rat.div_lt_iff' hq).mp k)

end CutLine
