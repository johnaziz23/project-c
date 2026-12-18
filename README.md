# Project C

Project C uses AI to identify open mathematical problems and develop proofs. This repository publishes the proofs, the reasoning behind them and the Lean files you can use to check them. The problem-selection software stays private.

## Rainio’s annulus conjecture

[Read the proof](Rainio.md) · [Inspect the theorem](ProjectC/Rainio.lean#L76) · [Check the statement](CheckRainio.lean) · [Original paper](https://doi.org/10.1007/s40627-022-00092-5)

As two points rotate inside an annulus, how does the largest cross-ratio change? Oona Rainio’s Conjecture 4.3 asks whether it decreases through a quarter-turn. We prove **strict decrease through a half-turn** for the specified order of the two boundary circles.

The key is to reflect the points twice. Equality at both steps would force an outer boundary point to lie on two different lines through the centre of rotation. Their only intersection lies strictly inside the circle.

We found no earlier proof in our [priority review](PRIORITY.md). We welcome references and independent checks of the formal statement.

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
