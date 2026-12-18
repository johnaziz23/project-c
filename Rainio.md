# Two reflections prove strict decrease in Rainio’s annulus problem

[Lean formalization](ProjectC/Rainio.lean) · [Statement check](CheckRainio.lean)

## Claim and scope

Oona Rainio, [Intrinsic metrics in ring domains](https://doi.org/10.1007/s40627-022-00092-5), Conjecture 4.3, asks about the following maximum through a quarter-turn. We prove strict decrease for the same ordered cross-ratio through a half-turn. The order of the two boundary circles matters. This extension does not assert monotonicity of the full Möbius metric through a half-turn.

Let $0<r<k<1$ and $0<q<\min(k-r,1-k)$. Identify the real number $k$ with the point $K=(k,0)$, and put
$$
 x_\theta=k+qe^{i\theta},\qquad y_\theta=k-qe^{i\theta}.
$$
For $|a|=1$ and $|b|=r$ write
$$
 F_\theta(a,b)=\frac{2q|a-b|}{|a-x_\theta|\,|b-y_\theta|},
 \qquad M(\theta)=\max_{|a|=1,\ |b|=r} F_\theta(a,b).
$$
Both targets have moduli in $[k-q,k+q]\subset(r,1)$, so the denominators are positive and the compact product of circles gives attainment.

**Theorem.** If $0\le u<v\le\pi$, then $M(u)>M(v)$.

## 1. Returning points to their circles

Fix targets $x,y$ of moduli strictly between $r$ and $1$. Temporarily allow $|A|\ge1$ and $|B|\le r$. We can replace them by points of their prescribed circles without decreasing $|A-B|/(|A-x||B-y|)$. The improvement is strict if either radius was incorrect.

Here is the elementary fact used twice. Let $n=|P-S|$, $d=|P-T|$ with $n>d$. If the open segment from $P$ to $T$ meets the desired circle at $P'$, write $e=|P'-T|$ and $m=|P'-S|$. Then $0<e<d$ and $m\ge n-(d-e)$ by the triangle inequality. Hence
$$
 md-ne\ge (n-d)(d-e)>0.
$$
Thus moving to $P'$ strictly increases the distance ratio.

First, if $|A|>1$, apply this fact to $(P,S,T)=(A,B,x)$ when its ratio exceeds one. The segment crosses the unit circle since $|x|<1$. When its ratio is at most one, take $a=x/|x|$. Then $|a-B|\ge1-|B|>1-|x|=|a-x|$. In either case we have strictly improved the ratio. If $|A|=1$ keep $a=A$.

Second, if $|B|<r$, apply the same fact to $(B,a,y)$ when its ratio exceeds one. Now $|y|>r$ guarantees a crossing. Otherwise take $b=-ra$. Then $|b-a|=1+r>r+|y|\ge|b-y|$. Keep $b=B$ if it already has the correct radius. This order of replacements holds the other denominator fixed at each step.

## 2. Comparing two angles

Use the line $H$ through $K$ at angle $\alpha=(u+v)/2$ to the real axis. Choose coordinates centered at $K$ with horizontal axis $H$ and upward normal $(-\sin\alpha,\cos\alpha)$. The original origin has height $h=k\sin\alpha>0$. Write $t=q\sin((v-u)/2)>0$.

Reflection exchanges $x_v$ with $x_u$ and $y_v$ with $y_u$. Their respective heights are $t,-t$ and $-t,t$. Given any admissible $a,b$ at angle $v$, keep their horizontal coordinates and replace their heights $s,z$ by $-|s|,|z|$, obtaining $A,B$.

- The new vertical separation is $|s|+|z|\ge|s-z|$, so $|A-B|\ge|a-b|$.
- If $s>0$, reflection preserves the target distance and increases the squared distance to the original origin by $4sh$. If $s<0$, the point stays put and its squared target distance decreases by $4|s|t$. If $s=0$ both comparisons are equalities.
- If $z<0$, reflection preserves the target distance and decreases the squared radius by $4|z|h$. If $z>0$, the point stays put and its squared target distance decreases by $4zt$. If $z=0$ both comparisons are equalities.

Consequently $|A|\ge1$, $|B|\le r$, $|A-x_u|\le|a-x_v|$, and $|B-y_u|\le|b-y_v|$. Section 1 now returns the points to their circles. The resulting value at $u$ strictly exceeds the starting value at $v$ unless **both original points lie on $H$**. In that exceptional case the unchanged pair has equal values at $u$ and $v$.

## 3. Strictness without a uniqueness assumption

Choose any intermediate angle $w\in(u,v)$ and any maximizer at $v$. Compare first from $v$ to $w$, then from $w$ to $u$. Each step is nondecreasing in value. If the first step is an equality, retain the original pair. Equality again would put the same outer point on the bisectors at angles $(v+w)/2$ and $(w+u)/2$. They are distinct lines through $K$, since their angles differ by $(v-u)/2\in(0,\pi/2]$. Their only common point is $K$, which has modulus $k<1$. This is impossible. Hence at least one step is strict, proving the theorem. $\square$
