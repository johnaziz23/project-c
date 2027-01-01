# Midpoint heights under a Catalan tree transformation

Antti Karttunen's [A402822](https://oeis.org/A402822) and [A402823](https://oeis.org/A402823) record midpoint heights for two growing Dyck paths. Both entries suggest that height one occurs precisely at odd indices. We prove this observation and locate a second infinite family of fixed heights. The separate questions of eventual periodicity remain open here.

**Theorem.** Write $h_n$ and $h'_n$ for the two heights, indexed from 1. For either sequence the value at every odd index is 1, and the value at every even index is 2 or 4. More precisely,
$$
h_{4j+10}=h'_{4j+8}=4\qquad (j\ge0).
$$
Thus beyond the initial exceptions only one residue class modulo four in each sequence remains undetermined.

## Two subtrees at the midpoint

Write $e$ for the empty tree and $[a,b]$ for a node with subtrees $a,b$. Its word is $1w(a)0w(b)$, with $w(e)$ empty. A tree of size $m$ has $m$ ones and $m$ zeros. Define $J(t)=[t,e]$ and $K(t)=[e,t]$. The tree operation $F$ has four rules:
$$
\begin{aligned}
F(e)&=e,\\
F([e,r])&=[F(r),e],\\
F([[e,b],r])&=[e,F([b,r])],\\
F([[x,b],r])&=[F([b,r]),F(x)]\quad(x\ne e).
\end{aligned}
$$
These are the cases of OEIS [A082358](https://oeis.org/A082358) using the recursive FORK description; the source correspondence is given below. Each call decreases size, and induction shows that $F$ preserves size.

Start from the words 101010 and 101100, respectively. In each sequence replace $T$ by $J(F(T))$ at the next step. At every index from 2 on the tree has the form
$$
T=[[L,R],e],\qquad w(T)=11w(L)0w(R)0.
$$
Indeed at index 2 the subtree sizes are $(2,0)$ in both cases. When $L$ is nonempty the last rule gives
$$
(L,R)\longmapsto(F(J(R)),F(L)).
$$
Consequently $(|L|,|R|)$ becomes $(|R|+1,|L|)$ and the left subtree stays nonempty. At indices $2k+2$ and $2k+3$ the size pairs are respectively $(k+2,k)$ and $(k+1,k+2)$.

Measure the excess of zeros over ones in the right half. At $2k+3$ this half is exactly $w(R)0$, giving height one. At $2k+2$ the half consists of the final two bits of $w(L)$ followed by $0w(R)0$. A nonempty Dyck word ends in 10 or 00, giving 2 or 4 respectively. The two starting words give height one directly.

## A second return

Two steps act on the left subtree by $G(t)=F(J(F(t)))$. Let $u=[e,e]$ and $B(t)=[u,t]$. Substitution in the four rules gives
$$
G(B(t))=K(B(F^2(t)))\quad(t\ne e),\qquad
G(K(B(t)))=B(J(G(t))).
$$
For the first identity use $F(B(t))=K(J(F(t)))$, $F(J(K(a)))=K(F(J(a)))$, and $F(J(J(a)))=B(F(a))$ for nonempty $a$. For the second use $F(K(a))=J(F(a))$ and the same identities.

In the first orbit $L=B(K(u))$ at index 6. In the second $L=B(u)$ at index 4. Four steps therefore replace $B(t)$ by $B(J(G(F^2(t))))$ and preserve the nonempty argument condition. The inner tree $G(F^2(t))$ is nonempty since $G$ adds one node. Hence the new word for $L$ ends in 00, proving the refinement. The first such returns are at 10 and 8, not 6 and 4. ∎

## Source correspondence

The source data used were the [31 December 2026 OEIS export](https://github.com/oeis/oeisdata/tree/68e507827919acaee9083f6f70bef6baa912ae51/seq). [A122241](https://oeis.org/A122241) and [A122244](https://oeis.org/A122244) start at Catalan indices 4 and 5. [A122242](https://oeis.org/A122242) and [A122245](https://oeis.org/A122245) give the corresponding [A014486](https://oeis.org/A014486) words, initially 42 and 44 in decimal. [A122237](https://oeis.org/A122237) applies A082358 and then [A057548](https://oeis.org/A057548). The latter lists the primitive words in order: wrapping a word in 1 and 0 is an order-preserving bijection onto those words, so this last operation is exactly $J$.

The A082358 entry specifies [FORK](https://oeis.org/A122201) applied to [A123496](https://oeis.org/A123496). First perform the local operation, then recurse on the resulting children. The local operation is [right rotation, or exchange if impossible](https://oeis.org/A074680), followed by [exchange](https://oeis.org/A069770) only when the original left-left subtree was nonempty. The order of these tests matters. Finally [A402820](https://oeis.org/A402820) reads bits from the right; Dyck words have even length so the middle-bit convention for odd lengths never arises.
