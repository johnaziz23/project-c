prelude
import Init.Data.List.Pairwise
import Init.Omega

namespace Lac
abbrev Word := Nat → Nat

-- Low-order base-four digits are the successive offsets in the four rows.
def raw (a : Nat) : Nat :=
  if a == 23 then 6912902469732
  else if a == 24 then 27651303053412
  else if a == 25 then 110606448892004
  else 442422737279076

def off (a i : Nat) := raw a / 4^i % 4
def letter (a x i : Nat) := (x + off a i) % 3

def three (a b c x y z i : Nat) : Nat :=
  if i < a then letter a x i
  else if i < a+b then letter b y (i-a)
  else letter c z (i-(a+b))

def allN : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => f n && allN n f

def anyN : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n+1, f => f n || anyN n f

def distinct (w : Word) (d i : Nat) :=
  anyN d fun j => w (i+j) != w (i+d+j)

def sqTest (w : Word) (n a : Nat) :=
  allN (n/2) fun e =>
    allN (min a (n+1-2*(e+1))) (distinct w (e+1))

def localTest (a x : Nat) :=
  allN 4 fun b => allN 4 fun c => allN 3 fun y => allN 3 fun z =>
    x == y || y == z || sqTest (three a (b+23) (c+23) x y z) (a+b+c+46) a

set_option maxHeartbeats 4000000

def syncTest (a x : Nat) :=
  allN 4 fun b => allN 3 fun y => x == y ||
    allN a fun i => allN 4 fun c => allN 3 fun z =>
      (i == 0 && c+23 == a) ||
      anyN (min (c+23) (a+(b+23)-i)) fun j =>
        three a (b+23) 23 x y 0 (i+j) != letter (c+23) z j

-- The empty and terminal cases in the finite ranges are included.
theorem syncTest_23 : syncTest 23 0 = true := by decide +kernel
theorem localTest_23 : localTest 23 0 = true := by decide +kernel
theorem syncTest_24 : syncTest 24 0 = true := by decide +kernel
theorem localTest_24 : localTest 24 0 = true := by decide +kernel
theorem syncTest_25 : syncTest 25 0 = true := by decide +kernel
theorem localTest_25 : localTest 25 0 = true := by decide +kernel
theorem syncTest_26 : syncTest 26 0 = true := by decide +kernel
theorem localTest_26 : localTest 26 0 = true := by decide +kernel
end Lac
