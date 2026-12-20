# Three questions from the OEIS

Lean 4.28.0 proofs, 20 December 2026. Run `sh check.sh` in this directory with the pinned Lean toolchain installed. Only core Lean is needed. The script checks the sources, prints the theorem dependencies and runs leanchecker from a fresh temporary directory for compiled files.

## [A392057](https://oeis.org/A392057) · Infinitely many twos

Alex Ratushnyak asks whether the recurrence a(0) = 0, a(n) = wt(a(n−1)) + wt(n) contains more than four twos, or even infinitely many. Here wt counts ones in binary.

For any t ≥ 1 set m = 2^t + 2 and k = 2^m + 1 − m. Then **a(2^k) = 2**. The first three indices supplied by this family are 8192, 2^59 and 2^1015. This is a sufficient condition and does not classify all occurrences.

The trick is to index positions j by their distance i = 2^k − 1 − j from the last k-bit integer. Then wt(j) = k − wt(i). Tracking the deficit m − wt(a(j)) bounds it between 0 and wt(i) for i ≥ 4, strictly positive when wt(i) ≥ 2. These bounds force the final few steps, ending with a(2^k − 1) = 2^m. Both summands in the next step therefore have weight one. See [the family and unboundedness proofs](Binary.lean#L149).

## [A316312](https://oeis.org/A316312) · Appending two zeros

Let S(k) sum decimal digit sums from 0 through k−1. Including zero changes nothing. In each block 10j through 10j+9, the prefix contributes ten times its digit sum and the last digits contribute 45. Applying S(10k) = 10S(k) + 45k twice gives

**S(100k) = 100(S(k) + 9k).**

Thus for positive k the average increases by exactly nine. It is an integer after the change exactly when it was an integer before. This proves both directions of the question in Debapriyay Mukhopadhyay’s entry. See [the identity and equivalence](Sum.lean#L43).

## [A292684](https://oeis.org/A292684) · At most nine multipliers

M. F. Hasler asks whether more than nine positive multipliers k without trailing zeros can preserve the ratio of N to its suffix s after dropping the first digit. Write kN = d·10^p + r with 1 ≤ d ≤ 9 and 0 < r < 10^p. Equality of the ratios forces r = ks, so k(N−s) = d·10^p.

Two multipliers with the same d must differ by a factor of 10 to an integer power. The larger would end in zero unless they coincide. There are only nine choices of d. All nine occur for N = 11 with k from 1 through 9.

[Nine.A292684](Nine.lean#L67) bounds every duplicate-free list of valid multipliers. It allows any fixed s, so it also covers the required suffix and needs no divisibility assumption on N. Nine.sharp supplies the example. This answers [A292685](https://oeis.org/A292685) as well, counted once.

## Scope

The questions appear in the OEIS comments. Searches by identifier across the web, GitHub, Zenodo and OpenAlex did not identify earlier answers to these three questions. This is not a priority certificate. In particular, the digit-sum rule follows from a standard block summation. Lean checks the mathematical claims as stated in the files. It cannot establish novelty or OEIS acceptance.
