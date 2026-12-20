# Three questions from the OEIS

Lean 4.28.0 proofs, 20 December 2026. Run `sh check.sh` in this directory with the pinned Lean toolchain installed. Only core Lean is needed. The script checks the sources, prints the theorem dependencies and runs leanchecker from a fresh temporary directory for compiled files.

## [A392057](https://oeis.org/A392057) · Infinitely many twos

Alex Ratushnyak asks whether the recurrence a(0) = 0, a(n) = wt(a(n−1)) + wt(n) contains more than four twos, or even infinitely many. Here wt counts ones in binary.

For any t ≥ 1 set m = 2^t + 2 and k = 2^m + 1 − m. Then **a(2^k) = 2**. The first three indices supplied by this family are 8192, 2^59 and 2^1015. This is a sufficient condition and does not classify all occurrences.

The trick is to index positions j by their distance i = 2^k − 1 − j from the last k-bit integer. Then wt(j) = k − wt(i). Tracking the deficit m − wt(a(j)) bounds it between 0 and wt(i) for i ≥ 4, strictly positive when wt(i) ≥ 2. These bounds force the final few steps, ending with a(2^k − 1) = 2^m. Both summands in the next step therefore have weight one. See [the family and unboundedness proofs](Binary.lean#L149).

## [A260906](https://oeis.org/A260906) · Cubes and triples

On 20 November 2015 Robert Israel asked whether infinitely many positive integers $n$ satisfy $s(3n)=s(n^3)$ without ending in zero. Here $s$ sums decimal digits.

For every integer $l\ge 3$, put $y=10^l$, $z=y-1$ and $x=10^{23l}$. Take

$$n=z(3x^4+3x^3-x^2+3x+3).$$

These numbers grow without bound and end in **7**. We show that **both digit sums equal $234l$**.

The quartic is $t_3$ from [Hare, Laishram and Stoll, *Stolarsky’s conjecture and the sum of digits of polynomial values*](https://www.isid.ac.in/~shanta/PAPERS/Stolarsky.pdf). Its cube has thirteen positive coefficients. In ascending order they are

$$27,81,54,54,225,198,53,198,225,54,54,81,27.$$

**The cube.** Each coefficient $c$ contributes a separate block $cz^3$ since $cz^3<y^4\le x$. In base $y$ its four blocks from left to right are

$$c-1,\quad y-3c,\quad 3c-1,\quad y-c.$$

The outer pair and inner pair each sum to $y-1$. Each pair therefore consists of complementary strings of $l$ decimal digits, allowing leading zeros. This gives $18l$ per coefficient and $13\cdot18l=234l$ overall.

**The triple.** Borrow once to remove the negative coefficient. The five base-$x$ blocks of $3n$ are

$$9z,\quad 9z-1,\quad x-3z,\quad 9z,\quad 9z.$$

For $a=3,9$, splitting $az=(a-1)y+(y-a)$ gives $s(az)=9l$. Subtracting one decreases the digit sum by one. The middle block is the decimal complement of $3z-1$ across $23l$ digits. Hence the total is

$$3(9l)+(9l-1)+9(23l)-(9l-1)=234l.$$

This explains the spacing. The triple needs another $207l$ beyond its three unchanged blocks, so we use $207l/9=23l$ positions.

[Cube.lean](Cube.lean#L136) proves the existence of a solution ending in 7 above every natural-number bound. [cubeSum](Cube.lean#L72) and [tripleSum](Cube.lean#L103) verify both exact sums.

## [A292684](https://oeis.org/A292684) · At most nine multipliers

M. F. Hasler asks whether more than nine positive multipliers k without trailing zeros can preserve the ratio of N to its suffix s after dropping the first digit. Write kN = d·10^p + r with 1 ≤ d ≤ 9 and 0 < r < 10^p. Equality of the ratios forces r = ks, so k(N−s) = d·10^p.

Two multipliers with the same d must differ by a factor of 10 to an integer power. The larger would end in zero unless they coincide. There are only nine choices of d. All nine occur for N = 11 with k from 1 through 9.

[Nine.A292684](Nine.lean#L67) bounds every duplicate-free list of valid multipliers. It allows any fixed s, so it also covers the required suffix and needs no divisibility assumption on N. Nine.sharp supplies the example. This answers [A292685](https://oeis.org/A292685) as well, counted once.

## Priority review · 20 December 2026

- **A392057.** [QuantQJ’s 5 December proof](https://github.com/QuantQJ/oeis-proofs/blob/ac8869ced42c90da1d47ec27602f0f201ab84e02/A392057-occurrences/README.md) establishes seven occurrences through 2^505 and explicitly leaves infinitude open. Our result concerns infinitude. We make no claim to the first discovery of a fifth occurrence.
- **A260906.** The quartic and its positivity property come from the paper cited above. We found no prior answer to Israel’s infinitude question in the OEIS comments, web searches or the GitHub, Zenodo and OpenAlex results checked. A search by identifier can miss work under another name.
- **A292684.** Hasler gives the example N = 11 in the original entry. The result here is the universal upper bound. We found no earlier proof of that bound or of infinitude for A392057 in the sources checked. Priority remains provisional.
- **Correction.** We removed A316312 from this collection. [Asinomás and Henry answered it on 20 May 2021](https://math.stackexchange.com/questions/4145487/). Their identity also implies the converse. Our initial search missed these answers.
