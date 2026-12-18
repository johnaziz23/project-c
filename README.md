# Project C · Lean proofs for review

**27 checked results across four research drafts.** The original problems remain only partially formalized. This AI-assisted project uses Lean to separate proved statements from steps that still need mathematical work. No priority claim is intended.

## Start here

[Interpolation.lean](ProjectC/Interpolation.lean) proves a classification with **no continuity hypothesis**. Let $F$ be strictly increasing on $[1,\infty)$. Take any two pairs $(x,y),(u,v)$ in that range with both differences $F(x)-F(y)$ and $F(u)-F(v)$ below the same real threshold. For positive weights $a,b$, require

$$ F(ax+bu)-F(z) < \mu \qquad\text{whenever } z\ge ay+bv, $$

where $\mu$ is the threshold and both new arguments are at least one. The weights need not sum to one.

The theorem `interpolation_iff` shows that this rule holds for all such inputs exactly when $F(x)=c\log x + F(1)$ for some $c>0$ on that range. For necessity, use two identical pairs and rescale them down. Swapping their coordinates forces equality of scaled differences. [Classification.lean](ProjectC/Classification.lean) finishes by applying integer bounds to an additive function on the nonnegative ray. The remaining geometric question is which profiles arise from holomorphic maps.

## What the kernel checks

| Research target | Count | Proved here | Still needed |
|---|---:|---|---|
| Q2840 · [Rainio, Conjecture 4.3](https://doi.org/10.1007/s40627-022-00092-5) | 13 | [Fold inequalities](ProjectC/Fold.lean), [sphere crossings and fallback points](ProjectC/Recovery.lean), [strict two-sphere recovery in real normed spaces](ProjectC/Spheres.lean), [two auxiliary rotation results](ProjectC/Rotation.lean) | Realize the mirror in the original coordinates, compose the comparisons, exclude simultaneous equality and connect to maxima. The declaration Rainio is a definition. |
| Q3337 · [Efraimidis and Gumenyuk, Problem 5.4](https://arxiv.org/abs/2411.10222) | 6 | [Profile lemmas](ProjectC/Profiles.lean), symmetric scaling and the scalar classification above | Prove the analytic bounds and geometric realization, and handle the separate fixed-level question. |
| Q3336 · [Same paper, Problem 5.2](https://arxiv.org/abs/2411.10222) | 3 | [Projection of a common segment under stated hypotheses and two punctured-disk inequalities](ProjectC/Cover.lean) | Supply the actual covering geometry, disk convexity and full counterexamples. |
| Q4781 · Pole resonance | 5 | Inconsistency of normalized polynomial systems for every complex resonant root at [N=2](ProjectC/Resonance.lean), [3](ProjectC/Index3.lean), [4](ProjectC/Index4.lean), [5](ProjectC/Index5.lean), [6](ProjectC/Index6.lean) | Derive the normalization from a pole, and treat arbitrary indices. |

The Q numbers are [catalogue](https://github.com/10m-u/open-problems-catalog) identifiers. For Q4781, set $n=N+2$, $c_0=1$ and $2q^n=1-n$. The equations checked individually for $1\le j\le n$ are

$$ (j-1+2q^j)c_j+c_{j-1}+q^j\sum_{i=1}^{j-1}c_i c_{j-i}=0. $$

At $j=n$ the first term vanishes. Lean checks explicit polynomial combinations leading to $1=0$. The Python generators use SymPy and are optional. Reviewers can compare each expanded hypothesis to this recurrence.

## Reproduce

With Elan and Git installed, run from the repository root on macOS or Linux.

```sh
lake exe cache get
./verify-local.sh
```

Lean and Mathlib are pinned to 4.28.0. The script builds the library, compares the reported dependencies with [axioms.txt](axioms.txt), and runs Lean's kernel replay tool on the project modules using their existing imports. Every listed proof uses only `propext`, `Classical.choice` and `Quot.sound`. The audit covers the printed theorem names. It cannot establish that a formal statement captures an external problem.

To regenerate the resonance sources with SymPy installed, run `python3 make_cert.py` and `python3 make_more.py`, inspect the diff and repeat verification.

Feedback is welcome via issues. Please cite a theorem name, the relevant source statement and any disputed hypothesis or missing implication.
