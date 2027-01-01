# A nonnormal space in which every indicator is a pointwise limit of clopen indicators

**Abstract.** We construct in ZFC a zero-dimensional Hausdorff space of cardinality continuum with two disjoint closed discrete sets having no disjoint open neighborhoods. Every binary labeling of the space is eventually matched at each point by a sequence of continuous binary labelings. This gives a nonnormal $Q_f$-space, answering [Gabriyelyan, Osipov and Reznichenko, Problem 2.18](https://arxiv.org/pdf/2601.00733#page=7), and answers [Osipov and Reznichenko, Question 3.5](https://arxiv.org/pdf/2610.08206v1#page=7) negatively.

## Two kinds of ends

Let $\omega$ start at zero. Fix a free ultrafilter $\mathcal U$ on $\omega$. A row is a function $f:\omega\to\omega$. A branch is a pair
$$v=(j,(f_k)_{k\in\omega})\quad\text{such that}\quad f_k(j)\ge k\quad\text{for every }k.$$
Write $j(v)=j$ and $v[k]=f_k$. Use all rows and all branches. The space has three disjoint sorts of points:
$$a_f,\qquad b_v,\qquad d_{v,k}\quad(k\in\omega).$$
All the $d$'s are isolated. A neighborhood base at $a_f$ consists of
$$U(f,m)=\{a_f\}\cup\{d_{v,k}:v[k]=f,\ f(j(v))\ge m\}\qquad(m\in\omega).$$
At $b_v$ use
$$V(v,S)=\{b_v\}\cup\{d_{v,k}:k\in S\}\qquad(S\in\mathcal U).$$
These define a topology since the filters at each end are closed under finite intersections and distinct basic neighborhoods with different centers among the ends meet only in isolated points.

All the basic neighborhoods are clopen. At $b_v$ the part of $U(f,m)$ on its branch has indices $k\le f(j(v))$, hence is avoided by a tail. Conversely, at $a_f$ the neighborhood $U(f,f(j(v))+1)$ avoids all of $V(v,S)$. Distinct row neighborhoods have no common point, nor do neighborhoods belonging to distinct branches. A singleton isolated point can be avoided by the same threshold at rows and by a tail at branches. Thus the space is Hausdorff with a clopen base, in particular Tychonoff. Its cardinality is continuum by the countable sequence description.

## Why the ends cannot be separated

The sets $A=\{a_f\}$ and $B=\{b_v\}$, ranging over all indices, are closed and discrete. Let $O$ be any open neighborhood of $A$. Choose $m(f)$ with $U(f,m(f))\subseteq O$.

**Claim.** For some column $j$, the values
$$\{ f(j):m(f)\le f(j)\}$$
are unbounded. Otherwise choose for each $j$ a strict bound $c_j$ and take the row $f(j)=\max(j,c_j)$. At $j=m(f)$ its entry is eligible but not below the strict bound. This is impossible.

Choose rows $f_k$ at that column with $f_k(j)\ge\max(k,m(f_k))$. They form a branch $v$ with **every** $d_{v,k}$ in $O$. Consequently $b_v\in\overline O$. No two disjoint open sets can contain $A$ and $B$ respectively.

## Reading any labeling continuously in the limit

Fix an arbitrary function $h:X\to\{0,1\}$. For each $n$ define $h_n$ as follows.

* At all row ends retain $h$.
* In columns $j(v)\le n$ retain $h$ on $b_v$ and the first $n+1$ isolated points of its branch. Give every later point of that branch the value $h(b_v)$.
* In columns $j(v)>n$ label each $d_{v,k}$ by $h(a_{v[k]})$. Label $b_v$ by the unique bit occurring on an ultrafilter-large set of those indices.

Every branch end now has a neighborhood of constant label. At $a_f$ take the threshold $1+\max_{j\le n}f(j)$. This removes all the first $n+1$ columns from its neighborhood, leaving only points colored by that row. So $h_n$ is continuous. The value at $b_v$ stabilizes by $j(v)$ and the value at $d_{v,k}$ by $\max(j(v),k)$.

For $C\subseteq X$ use $h=\mathbf1_C$. Then
$$C=\bigcup_{i\ge0}\bigcap_{n\ge i}\{h_n=1\}.$$
For each fixed $i$, give the intersection value zero. If a point is outside it, give it value $1/(j+1)$ where $j$ is the least nonnegative integer with $h_{i+j}=0$ there. This function is locally constant off the intersection, and continuous on it because any finite prefix of tests stays satisfied on a neighborhood. Thus each intersection is a zero set. Applying the same formula to the complement gives the CZ property. Thus every subset is CZ, not just every closed subset. ∎

The ultrafilter matters for approximation, not for the diagonal obstruction. An ordinary cofinite filter need not select a bit of an arbitrary coloring of the rows encountered on one branch.
