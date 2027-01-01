# A short weak zugzwang has dyadic value

**Abstract.** Suppose that at a single position of a short normal-play partizan game, every move makes the position strictly worse for the mover. No such assumption is made after the first move. We show that the position equals a dyadic number, answering Problem 5.21 negatively and proving Conjecture 6.6 of Kant and Larsson [1]. In a binary search for the value, every unsuccessful numerical test is itself the value of a proper subposition.

## 1. Statement and conventions

Write a finite game as $G=\{G^L\mid G^R\}$, using the superscripts for arbitrary individual options. Equality means indistinguishability by outcome in every disjunctive sum, not identity of trees. We use the usual order: $X\le Y$ if Right wins second in $X-Y$. In particular
$$
 X\le Y \iff
 (\nexists X^L\ge Y)\quad\text{and}\quad(\nexists Y^R\le X).
 \tag{1}
$$
Indeed these are exactly the two kinds of possible first moves by Left. This is a partial order on values, not a total order. Write $X<Y$ for $X\le Y$ and $Y\not\le X$. In particular no left option is at least its parent, and no right option is at most its parent.

**Theorem.** Suppose $A<G$ for each left option $A$ of $G$, and $G<B$ for each right option $B$ of $G$. Then $G$ equals the canonical game of $m/2^k$ for some integer $m$ and some $k\ge0$.

The hypotheses concern only the displayed form at its root. A subposition is reached by any sequence of option steps, not necessarily alternating. The terms *proper* and *strict descendant* exclude the root.

## 2. A failed comparison leaves a witness

**Lemma.** Assume only $G\le G^R$ for each right option of $G$. Let $D$ be any short game whose left options are all strictly below $G$. If $D\not\le G$, some proper subposition of $G$ equals $D$.

**Proof.** Among the subpositions $X$ of $G$, including $G$, with
$$
 G\le X,\qquad D\not\le X,
$$
choose one of least height. By (1) some right option $B$ of $X$ satisfies $B\le D$: the alternative would be a left option of $D$ at least $X$, hence at least $G$.

Now $B\not\le G$ by (1) applied to $G\le X$. If $G\le B$, minimality gives $D\le B$, so $B=D$, as required. Otherwise, (1) applied to $B\not\le G$ gives either a left option $A$ of $B$ with $G\le A$, or a right option of $G$ at most $B$. The latter would imply $G\le B$ by hypothesis. In the former case $D\not\le A$ by (1) applied to $B\le D$. Thus $A$ is a smaller witness than $X$, impossible. ∎

Interchanging players reverses all inequalities. Thus if $G^L\le G$ for each left option, all right options of $D$ exceed $G$, and $G\not\le D$, the same conclusion holds.

## 3. Numerical search

Maintain optional dyadic endpoints $a<G<b$, with each inequality required only when its endpoint is present. Initially both endpoints are absent. Test the game
$$
 D=\{a\mid b\}
$$
omitting absent options. This is always a canonical dyadic. With no endpoints it is zero. With only the lower endpoint it is the successor of a nonnegative integer; with only the upper it is the predecessor of a nonpositive integer. When both are present they have the form $m/2^k,(m+1)/2^k$; the test is their midpoint $(2m+1)/2^{k+1}$. These assertions follow from the canonical integer and dyadic option formulas [1, Proposition 4.8] and persist upon replacing either endpoint by the test. In particular the test lies strictly inside the current interval.

If $G\not\le D$, (1) gives a left option of $G$ at least $D$, since the possible right option $b$ cannot be at most $G$. This implies $D<G$. Dually $D\not\le G$ implies $G<D$. Thus incomparability cannot occur. In case of equality stop; otherwise replace the endpoint on the same side of $G$ as the test by $D$.

By the lemma or its dual each failed test equals a proper subposition of $G$. All later tests are strictly inside the new interval, so no failed value recurs. There are only finitely many subpositions. Consequently equality occurs after at most as many failures as there are distinct proper subposition values. This proves the theorem. ∎

## 4. One-sided positions

The paper’s condition can also be read as quantifying over *pairs* of left and right options, making it vacuous if either list is empty. This reading gives the same conclusion. Every finite game is bounded above and below by integers, by induction on its tree. When Right has no moves, choose the least nonnegative integer $n$ with $G\le n$. Then $n\le G$: there is no right option of $G$, and if $n>0$, its only left option $n-1$ does not dominate $G$, by minimality. The case with no Left moves is dual. [Paired.lean](Paired.lean#L76) checks this reading as well.

**Reference.** [1] Prem Kant and Urban Larsson, [*A number game reconciliation*](https://arxiv.org/pdf/2507.04717v1), arXiv:2507.04717v1 (2025), Definitions 2.3 and 2.5, Proposition 4.8, Problem 5.21 (p. 28), Conjecture 6.6 (p. 31).
