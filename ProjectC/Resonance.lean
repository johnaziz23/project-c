import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination

namespace ProjectC.Resonance
set_option maxHeartbeats 2000000

/-- N = 2 only. The normalized coefficient equations through j = 4
are inconsistent at a resonant root. Analytic normalization remains external. -/
theorem index_two (q x y z : ℂ)
    (h : 2*q^4 + 3 = 0)
    (h1 : 2*q*x + 1 = 0)
    (h2 : (1+2*q^2)*y + x + q^2*x^2 = 0)
    (h3 : (2+2*q^3)*z + y + 2*q^3*x*y = 0)
    (h4 : z + q^4*(2*x*z+y^2) = 0) : False := by
  have e1 : -q^3/3 + x = (0 : ℂ) := by
    linear_combination (-q^3/3) * h1 + (x/3) * h
  have e2 : q^3/21 - q^2/14 + q/7 + y + 1/28 = (0 : ℂ) := by
    linear_combination (1/7 - 2*q^2/7) * h2 - (1/7 - 2*q^2/7) * (q^5/3 + q^2*x + 1) * e1 + (q^6/63 - q^4/126 - q^2/42 + q/21 + 2*y/7 + 1/84) * h
  have e3 : q^3/84 + q^2/14 + z + 1/28 = (0 : ℂ) := by
    linear_combination (-4*q^3/35 - 6*q^2/35 - 9*q/35 + 4/35) * h3 - (-4*q^3/35 - 6*q^2/35 - 9*q/35 + 4/35) * (2*q^3*y) * e1 - (-4*q^3/35 - 6*q^2/35 - 9*q/35 + 4/35) * (2*q^6/3 + 1) * e2 + (-4*q^8/2205 - 4*q^6/735 - q^5/630 - q^4/70 + q^3/420 + 4*q^2*z/35 + q^2/147 + 6*q*z/35 + q/420 + 9*z/35 + 13/980) * h
  have e4 : 1 = (0 : ℂ) := by
    linear_combination (43319552*q^3/19140625 + 43346176*q^2/19140625 - 42003712*q/19140625 + 25899744/19140625) * h4 - (43319552*q^3/19140625 + 43346176*q^2/19140625 - 42003712*q/19140625 + 25899744/19140625) * (2*q^4*z) * e1 - (43319552*q^3/19140625 + 43346176*q^2/19140625 - 42003712*q/19140625 + 25899744/19140625) * (-q^7/21 + q^6/14 - q^5/7 + q^4*y - q^4/28) * e2 - (43319552*q^3/19140625 + 43346176*q^2/19140625 - 42003712*q/19140625 + 25899744/19140625) * (2*q^7/3 + 1) * e3 + (10829888*q^9/1688203125 + 574017344*q^8/8441015625 + 57791264*q^7/1688203125 - 28955208*q^6/937890625 + 215583392*q^5/2813671875 - 529886068*q^4/2813671875 - 163544*q^3/8203125 + 23786416*q^2/401953125 - 10500928*q/401953125 + 140459311/401953125) * h
  exact one_ne_zero e4

#print axioms index_two
end ProjectC.Resonance
