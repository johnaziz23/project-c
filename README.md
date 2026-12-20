# Project C

Project C uses AI to identify open mathematical problems and develop proofs. This repository publishes the proofs, the reasoning behind them and the Lean files you can use to check them. The problem-selection software stays private.

## Three OEIS questions about digits and binary weight

| Question | Answer | Lean proof |
|---|---|---|
| [A392057](https://oeis.org/A392057) · Does the binary-weight recurrence return to 2 infinitely often? | Yes. An explicit family starts at indices 8192, 2⁵⁹ and 2¹⁰¹⁵. | [Binary.lean](Trio/Binary.lean#L149) |
| [A316312](https://oeis.org/A316312) · Does appending two zeros preserve digit-sum divisibility? | Yes, in both directions. The average digit sum increases by exactly nine. | [Sum.lean](Trio/Sum.lean#L49) |
| [A292684](https://oeis.org/A292684) · How many multipliers preserve the ratio after deleting the first digit? | At most nine when trailing zeros are excluded. All nine work for 11. | [Nine.lean](Trio/Nine.lean#L67) |

[Read the three proofs and priority notes](Trio/README.md). To check just these results, run `sh Trio/check.sh` from the repository root with Lean 4.28.0. They require no Mathlib dependencies.

## Rainio’s annulus conjecture

[Read the proof](Rainio.md) · [Inspect the theorem](ProjectC/Rainio.lean#L76) · [Check the statement](CheckRainio.lean) · [Original paper](https://doi.org/10.1007/s40627-022-00092-5)

As two points rotate inside an annulus, how does the largest cross-ratio change? Oona Rainio’s Conjecture 4.3 asks whether it decreases through a quarter-turn. We prove **strict decrease through a half-turn** for the specified order of the two boundary circles.

The proof compares two rotations using different lines of reflection. Equality at both steps would force an outer boundary point to lie on two different lines through the centre of rotation. Their only intersection lies strictly inside the circle.

## Two questions about digits

**Can six consecutive integers each be divisible by their Chung–Graham digit sum?** No. Five is the sharp maximum. Two equal digit sums just two positions apart force a common divisor of 2. The proof shows how this restriction rules out every possible six-term run.

[Read the proof](Chung.md) · [Lean theorem](ProjectC/Chung.lean#L214) · [Check the digit rule](CheckDigits.lean) · [OEIS A381585](https://oeis.org/A381585)

**Does every positive integer coprime to 5 have a multiple that collapses to 1 by halving even blocks of digits?** Yes. Appending either 12 or 28 preserves the ability to reach 1. The difference of 16 lets us reach every residue modulo any integer coprime to 10.

[Read the proof](Halving.md) · [Lean theorem](ProjectC/Halving.lean#L119) · [OEIS A389141](https://oeis.org/A389141)

Our [priority review](PRIORITY.md) on 18 December 2026 found no earlier solution to the Rainio, A381585 and A389141 questions. We welcome earlier references and independent checks of the formal statements.

## Two OEIS proofs with earlier solutions

| Problem | Result | Verification |
|---|---|---|
| [A381803](https://oeis.org/A381803) | An explicit missing residue for integers that are neither squarefree nor prime powers | [Lean](ProjectC/Radical.lean#L50) |
| [A401860](https://oeis.org/A401860) | Four infinite progressions on which both square and triangular number tests fail | [Lean](ProjectC/Triangular.lean#L57) |

[Read both proofs and prior work](Sequences.md) · [Check the statements](CheckOEIS.lean)

## Run the checks

With Git and [Elan](https://github.com/leanprover/elan) installed, run these commands from the repository root.

```sh
lake exe cache get
./verify-local.sh
```

The script builds the library, compares reported axioms with [the expected list](axioms.txt), checks the reader’s statements and replays the compiled project declarations. Lean and Mathlib are pinned to 4.28.0. For a deeper check of the geometry proof and all its imports, run `lake env leanchecker --fresh --verbose ProjectC.Rainio`.

## Review and use

Please [open an issue](https://github.com/johnaziz23/project-c/issues) with any earlier proof or discrepancy between a theorem and its source. Include the relevant theorem and a dated reference if available.

The code is public for inspection. All rights reserved where applicable. See the [rights notice](NOTICE.md).
