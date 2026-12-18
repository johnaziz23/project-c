import sympy as s
q,x,y,z=s.symbols("q x y z")
h=2*q**4+3
C=[q**3/3,-q**3/21+q**2/14-q/7-s.Rational(1,28),-q**3/84-q**2/14-s.Rational(1,28)]
H=[2*q*x+1,(1+2*q**2)*y+x+q**2*x**2,(2+2*q**3)*z+y+2*q**3*x*y,z+q**4*(2*x*z+y**2)]
D=[x-C[0],y-C[1],z-C[2],1]
def fmt(x):
 return str(x).replace("**","^")
proof=[]
for j in range(4):
 v=H[j]
 ds=[]
 for i in range(j):
  a=[x,y,z][i]
  w=v.subs(a,C[i])
  ds.append(s.cancel((v-w)/D[i]))
  v=w
 den=s.diff(v,[x,y,z][j]) if j<3 else v
 inv=s.invert(den,h,q)
 rem=s.cancel((D[j]-inv*v)/h)
 assert s.expand(D[j]-inv*H[j]+sum(inv*a*b for a,b in zip(ds,D))-rem*h)==0
 out=f"({fmt(inv)}) * h{j+1}"
 for i,t in enumerate(ds):
  out+=f" - ({fmt(inv)}) * ({fmt(t)}) * e{i+1}"
 out+=f" + ({fmt(rem)}) * h"
 proof.append(f"  have e{j+1} : {fmt(D[j])} = (0 : ℂ) := by\n    linear_combination {out}")
header="""import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination

namespace ProjectC.Resonance

/-- N = 2 only. The normalized coefficient equations through j = 4
are inconsistent at a resonant root. Analytic normalization remains external. -/
set_option maxHeartbeats 2000000 in
theorem index_two (q x y z : ℂ)
    (h : 2*q^4 + 3 = 0)
    (h1 : 2*q*x + 1 = 0)
    (h2 : (1+2*q^2)*y + x + q^2*x^2 = 0)
    (h3 : (2+2*q^3)*z + y + 2*q^3*x*y = 0)
    (h4 : z + q^4*(2*x*z+y^2) = 0) : False := by"""
with open('ProjectC/Resonance.lean','w') as out:
 print(header.replace("set_option maxHeartbeats 2000000 in\n","").replace("namespace ProjectC.Resonance","namespace ProjectC.Resonance\nset_option maxHeartbeats 2000000"),*proof,"  exact one_ne_zero e4","","#print axioms index_two","end ProjectC.Resonance",sep="\n",file=out)
