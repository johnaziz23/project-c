# A multiple that collapses to 1

[OEIS A389141](https://oeis.org/A389141) · [Question snapshot](https://github.com/oeis/oeisdata/blob/f18a7c94008e535ffaad9ba958205dc95e3faf75/seq/A389/A389141.seq) · [Move rules](https://github.com/oeis/oeisdata/blob/f18a7c94008e535ffaad9ba958205dc95e3faf75/seq/A389/A389140.seq) · [Lean proof](ProjectC/Halving.lean#L119)

Ali Sada’s entry asks whether every positive integer $n$ with $5\nmid n$ has a positive multiple that can be reduced to 1. A move selects a positive even block of consecutive decimal digits, without a leading zero, and replaces it by half its value. All other digits stay in place.

**Yes.** In fact, when $n$ is coprime to 10, numbers that collapse to 1 represent every residue modulo $n$.

## Two reusable endings

Both 112 and 128 collapse to 1. In 112, halve just the final 12 to get 16. In 128, halve the whole number repeatedly.

If $x$ collapses to 1, append either 12 or 28. Replay the moves on the original digits while keeping the last two digits untouched. This leaves 112 or 128, so the new number also collapses to 1.

For example, $11228=7\cdot1604$. The first moves give $11228\to1628\to828\to428\to228\to128$, followed by ordinary halving.

## Why every residue occurs

Suppose $\gcd(n,10)=1$. Let $S$ be the residues of positive numbers that collapse to 1. We have $1\in S$, and both maps below send $S$ into itself.

$$
f(x)=100x+12,\qquad g(x)=100x+28.
$$

Multiplication by 100 is invertible modulo $n$, so $f$ is injective. Since $S$ is finite, $f$ maps $S$ onto itself. For any $y\in S$, take $x\in S$ with $f(x)=y$. Then $g(x)=y+16$ belongs to $S$ too.

Adding 16 repeatedly reaches every residue because $n$ is odd. In particular, a positive number that collapses to 1 is divisible by $n$.

Finally write $n=2^e m$ with $m$ odd. Since $5\nmid n$, the previous argument supplies a multiple of $m$ that collapses to 1. Multiply it by $2^e$ and begin with $e$ whole-number halvings. This proves the claim.

## What Lean checks

[Halving.lean](ProjectC/Halving.lean) defines a restricted set of certificates and proves the residue argument. The theorem `legal` translates each certificate into a sequence of decimal substring moves. The final theorem `reachable` gives the requested multiple. The argument settles the existence question only. Other observations in the entry concern the smallest multiplier or inputs divisible by 5.
