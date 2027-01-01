# Weak zugzwang, square-free words and Dyck paths

## Must a weak zugzwang be a number?

**Yes, for short normal-play partizan games.** If all immediate moves make the position strictly worse for the mover, the game has the same outcome as a dyadic number in every disjunctive sum, for either starting player. A failed numerical comparison identifies a value deeper in the game tree. The search cannot encounter the same failed value twice.

[Kant and Larsson, Problem 5.21 and Conjecture 6.6](https://arxiv.org/pdf/2507.04717#page=31) · [Proof](Zugzwang.md) · [Lean: separate option tests](Zugzwang.lean#L346) · [Lean: paired test, including empty sides](Paired.lean#L76)

## Can one ternary word stay square-free at infinitely many prescribed sampling steps?

**Yes, if the steps grow sufficiently fast.** A square is a nonempty block repeated twice in a row. Start at step 1 and take each subsequent step at least $2\cdot 23^{40}$ times the previous step. There exists one infinite word over three letters such that reading positions $0,s,2s,3s,\ldots$ gives a square-free word for every listed step $s$.

The proof uses a substitution of Currie, Harju, Ochem and Rampersad. In the original question one can take both the first step and the gap factor to be $2\cdot 23^{40}$, without requiring coprimality. This does not address sampling at all offsets.

[Delépine, Ochem and Rosenfeld, Question 33](https://arxiv.org/pdf/2605.29853#page=24) · [Proof](Lacunary.md) · [Lean: explicit gap](Lacunary.lean#L76) · [Lean: Question 33](Lacunary.lean#L82)

## When do the two Dyck paths have midpoint height one?

**Exactly at odd indices**, as observed by Antti Karttunen for [A402822](https://oeis.org/A402822) and [A402823](https://oeis.org/A402823). Even indices give only 2 or 4. For every $j\ge 0$, the first sequence has height 4 at $4j+10$ and the second at $4j+8$. This proves the observations, not the separate periodicity questions.

[Proof and correspondence with the OEIS rules](Midpoint.md) · [Lean: odd indices](Midpoint.lean#L215) · [Even indices](Midpoint.lean#L188) · [Progressions](Midpoint.lean#L346)

## Verification

From the repository root with Lean 4.28.0 on PATH:

```sh
sh Round7/check.sh
```

The [script](check.sh) compiles all three proofs in a fresh temporary directory and compares 13 axiom reports with [the expected list](axioms.txt). It uses Lean core only. The finite checks in Local.lean can take several minutes. This batch runs separately from the main Lake build.

These proofs were developed with Codex and Project C. The prior-work search found no earlier proof of the two research answers above. That is not a priority guarantee. Please [report earlier proofs or statement discrepancies](https://github.com/johnaziz23/project-c/issues) with a reference.
