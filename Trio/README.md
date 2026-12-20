# Two questions from the OEIS

Lean 4.28.0 proofs, 20 December 2026. Run `sh check.sh` in this directory with the pinned Lean toolchain installed. Only core Lean is needed. The script checks the sources, prints the theorem dependencies and runs leanchecker from a fresh temporary directory for compiled files.

## [A392057](https://oeis.org/A392057) · Infinitely many twos

Alex Ratushnyak asks whether the recurrence a(0) = 0, a(n) = wt(a(n−1)) + wt(n) contains more than four twos, or even infinitely many. Here wt counts ones in binary.

For any t ≥ 1 set m = 2^t + 2 and k = 2^m + 1 − m. Then **a(2^k) = 2**. The first three indices supplied by this family are 8192, 2^59 and 2^1015. This is a sufficient condition and does not classify all occurrences.

The trick is to index positions j by their distance i = 2^k − 1 − j from the last k-bit integer. Then wt(j) = k − wt(i). Tracking the deficit m − wt(a(j)) bounds it between 0 and wt(i) for i ≥ 4, strictly positive when wt(i) ≥ 2. These bounds force the final few steps, ending with a(2^k − 1) = 2^m. Both summands in the next step therefore have weight one. See [the family and unboundedness proofs](Binary.lean#L149).

## [A292684](https://oeis.org/A292684) · At most nine multipliers

M. F. Hasler asks whether more than nine positive multipliers k without trailing zeros can preserve the ratio of N to its suffix s after dropping the first digit. Write kN = d·10^p + r with 1 ≤ d ≤ 9 and 0 < r < 10^p. Equality of the ratios forces r = ks, so k(N−s) = d·10^p.

Two multipliers with the same d must differ by a factor of 10 to an integer power. The larger would end in zero unless they coincide. There are only nine choices of d. All nine occur for N = 11 with k from 1 through 9.

[Nine.A292684](Nine.lean#L67) bounds every duplicate-free list of valid multipliers. It allows any fixed s, so it also covers the required suffix and needs no divisibility assumption on N. Nine.sharp supplies the example. This answers [A292685](https://oeis.org/A292685) as well, counted once.

## Priority review · 20 December 2026

- **A392057.** [QuantQJ’s 5 December proof](https://github.com/QuantQJ/oeis-proofs/blob/ac8869ced42c90da1d47ec27602f0f201ab84e02/A392057-occurrences/README.md) establishes seven occurrences through 2^505 and explicitly leaves infinitude open. Our result concerns infinitude. We make no claim to the first discovery of a fifth occurrence.
- **A292684.** Hasler gives the example N = 11 in the original entry. The result here is the universal upper bound. We found no earlier proof of that bound or of infinitude for A392057 in the sources checked. Priority remains provisional.
- **Correction.** We removed A316312 from this collection. [Asinomás and Henry answered it on 20 May 2021](https://math.stackexchange.com/questions/4145487/). Their identity also implies the converse. Our initial search missed these answers.
