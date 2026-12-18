# Project C · Three conjectures verified in Lean

18 December 2026 · AI-assisted proofs · Lean 4.28.0 and Mathlib 4.28.0

| Source | Result | Proof | Formal statement |
|---|---|---|---|
| Rainio, Conjecture 4.3 | Strict decrease of the ordered annulus supremum, extended to a half-turn | [Geometry](Rainio.md) | [Lean](ProjectC/Rainio.lean#L76) |
| OEIS A381803 | A missing residue for every integer that is neither squarefree nor a prime power | [Residues](Sequences.md#a381803--a-missing-residue) | [Lean](ProjectC/Radical.lean) |
| OEIS A401860 | Four infinite progressions where neither square–triangular pairing works | [Progressions](Sequences.md#a401860--four-progressions-of-failures) | [Lean](ProjectC/Triangular.lean) |

One conjecture comes from a journal article and two from OEIS entries. The [number theory proofs and source snapshots](Sequences.md) include the earlier modular observations for A401860. See [CheckOEIS.lean](CheckOEIS.lean) for equivalent arithmetic checks. Priority has not been independently established.

## Rainio’s Conjecture 4.3

[**Lean theorem**](ProjectC/Rainio.lean#L76) · [**Reader’s statement**](CheckRainio.lean) · [**Proof in ordinary mathematics**](Rainio.md) · [**Original conjecture**](https://doi.org/10.1007/s40627-022-00092-5)

In *Intrinsic metrics in ring domains* (2022), Oona Rainio asks whether an ordered cross-ratio supremum decreases as two points rotate through a quarter-turn. We prove strict decrease. The same argument works through a half-turn for this ordered choice of boundary circles.

For $0<r<k<1$ and $0<q<\min(k-r,1-k)$, set $x=k+qe^{i\theta}$ and $y=k+qe^{i(\pi+\theta)}$. The function is

$$
M(\theta)=\sup_{|a|=1,\ |b|=r}
\frac{|a-b|\,|x-y|}{|a-x|\,|b-y|}.
$$

* `ProjectC.Annulus.conjecture_4_3` states strict decrease on $[0,\pi/2]$ with the entire expression written out.
* `ProjectC.Annulus.half_turn` proves the stronger interval $[0,\pi]$. The order of the two circles is essential to the statement. We make no half-turn claim for the full Möbius metric.
* `Reader.rainio` in [CheckRainio.lean](CheckRainio.lean) restates the result using two angles, distances and a set of real values. It checks the translation to the image of a product of spheres.

## Verify the result

Install Elan and Git. In a checkout of this repository run

```sh
lake exe cache get
lake build ProjectC.Rainio
lake env lean CheckRainio.lean
lake env leanchecker --fresh --verbose ProjectC.Rainio
```

Lean and Mathlib are pinned to 4.28.0. The last command replays the compiled declarations and their imports in a fresh Lean environment. The theorem, its extension and the reader’s restatement report only `propext`, `Classical.choice` and `Quot.sound`. The broader repository check is `./verify-local.sh`.

## How the proof fits together

1. [Mirror](ProjectC/Mirror.lean) and [Transport](ProjectC/Transport.lean) express reflection in complex coordinates and use the inequalities in [Fold](ProjectC/Fold.lean).
2. [Recovery](ProjectC/Recovery.lean) and [Spheres](ProjectC/Spheres.lean) move the folded points back to the prescribed circles. Any required return strictly improves the ratio.
3. [Comparison](ProjectC/Comparison.lean) uses two different mirrors to exclude equality, even if a maximizing pair is not unique.
4. [Rainio](ProjectC/Rainio.lean) establishes attainment and proves strict monotonicity of the supremum.

This is an AI-assisted proof submitted for scrutiny. Lean verifies the formal statements. Source correspondence and priority are open to independent review. Please report any mismatch with the published definition or a prior proof via [issues](https://github.com/johnaziz23/project-c/issues). Earlier exploratory modules are outside this result’s dependency chain.
