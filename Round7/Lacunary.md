# Simultaneous square-free samples at lacunary steps

A ternary word is square-free if no nonempty finite word occurs twice consecutively. Index infinite words from zero. For a positive integer $s$ put $w\langle s\rangle_j=w_{js}$.

**Theorem.** Put $K=2\cdot23^{40}$. If $s_0=1$ and $s_{i+1}\ge K s_i$ for every $i\ge0$, there is an infinite square-free ternary word $w$ with every $w\langle s_i\rangle$ square-free.

This gives an affirmative answer to Question 33 of Delépine, Ochem and Rosenfeld [1], taking $p=k=K$ and adjoining 1 to their sequence. No coprimality is needed. The size of the constant is for convenience.

## 1. Expansion with one adjustable letter

Use the alphabet $\mathbb Z/3$. The following is the multivalued square-free substitution of Currie, Harju, Ochem and Rampersad, as stated in [1, Lemma 2]. A letter $x$ expands into any of the rows below, adding $x$ to every entry. Independent choices at every position preserve square-freeness on infinite words.

    01210212021012021201210
    012102120210201021201210
    0121021202102012021201210
    01210212021020121021201210

Every row starts with zero. At zero-based position 16 the first three rows read 1, 2, 0 respectively. These two facts let us keep a common origin and compensate for previous substitutions at other prescribed sites.

A depth-$t$ block expands one letter for $t$ rounds. Choices are fixed independently of the input letter, so the output is a fixed word translated by that letter. Every length in $[23^t,26^t]$ is available for $t\ge1$. Indeed, expanding first to $m\in\{23,24,25,26\}$ letters, the possible sums at the next depth fill $[m23^t,m26^t]$, and these four intervals overlap since $23(26^t-23^t)\ge23^t$.

**Control lemma.** At depth $t\ge2$, for any length in
$$
 [23^t+3,26^t-3],
$$
the offset at position 16 can be prescribed arbitrarily, and the offset at position zero remains zero.

To see this, expand for $t-1$ rounds to any available length $m$, then fix the first last-round row to have length $b\in\{23,24,25\}$ giving the desired offset. The other $m-1$ rows supply every length between $23(m-1)$ and $26(m-1)$. The resulting intervals translated by $b$ overlap for consecutive $m\ge23$, and their union contains the claimed range. The first letter through the earlier rounds was unchanged. This proves the lemma.

## 2. Keeping track of all old observations

We construct a succession of expansions from a coarser word to a finer one. At level $i$, each original coordinate $n$ reads coordinate $F_i(n)$ of the current input, with an additive offset $C_i(n)$. At level zero take $F_0(n)=n$, $C_0(n)=0$. Maintain
$$
 F_i(0)=C_i(0)=0,\qquad |s_i F_i(n)-n|\le 2s_i.
$$
The invariant concerns all coordinates, including those sampled many levels later.

Write $s=s_i, S=s_{i+1}, r=S/s$. Choose $t\ge40$ with $2\cdot23^t\le r<46\cdot23^t$. Since $26^{40}>47\cdot23^{40}$, we have $[r-20,r+20]\subset[23^t+3,26^t-3]$.

Let $d_j=F_i(jS)$. The new expansion has block starts
$$
 B_0=0,\qquad B_j=d_j-16\quad(j>0).
$$
Indeed $|d_j-jr|\le2$, so the starts are nonnegative and successive differences lie in $[r-20,r+20]$. Expand each input letter with a depth-$t$ block of the corresponding length. In block $j>0$ prescribe offset $-C_i(jS)$ at local position 16. Block zero requires no prescription, since all offsets at the origin vanish. All choices can be made before any input word is known.

Write the resulting expansion as
$$
 E_i(v)(u)=v(J_i(u))+A_i(u),
$$
where $J_i(u)=j$ when $B_j\le u<B_{j+1}$. Use the composite readings
$$
 F_{i+1}=J_i\circ F_i,\qquad C_{i+1}=C_i+A_i\circ F_i.
$$
They preserve the origin and satisfy **exactly**
$$
 F_{i+1}(jS)=j,\qquad C_{i+1}(jS)=0.
$$
If $F_{i+1}(n)=j$, then $jr-18\le F_i(n)<(j+1)r+2$. Thus $jS-20s\le n<(j+1)S+4s$, which proves the invariant at the next level.

## 3. Passing to infinitely many levels

For any finite number of levels, put an infinite square-free ternary word at the coarsest level and expand downwards. Such a seed exists, for example by the classical Thue construction. Every intermediate word is square-free, because each expansion has a common depth within the level and is a succession of allowed substitutions. If the words are $v_i=E_i(v_{i+1})$, then
$$
 v_0(n)=v_i(F_i(n))+C_i(n).
$$
Consequently $v_0\langle s_i\rangle=v_i$ at every constructed level. This identity is unaffected by later choices of coarser words. It does not require separately assigning letters at potentially conflicting multiples.

Take a subsequence of the finite-stage outputs stabilizing at each coordinate by the diagonal principle for a finite alphabet. A square in any fixed sample of the limit would use only finitely many original coordinates and would therefore appear in sufficiently late outputs, a contradiction. ∎

[1] Thomas Delépine, Pascal Ochem and Matthieu Rosenfeld, [*Pairs of square-free arithmetic progressions in infinite words*](https://arxiv.org/pdf/2605.29853v1), arXiv:2605.29853v1, Lemma 2 and Question 33.
