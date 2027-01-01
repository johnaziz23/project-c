# A nonnormal Qf-space

**Yes** to [Gabriyelyan, Osipov and Reznichenko, Problem 2.18](https://arxiv.org/pdf/2601.00733#page=7). There exists a Tychonoff space in which every subset is a countable union of zero sets and a countable intersection of cozero sets, but two disjoint closed sets cannot be separated by disjoint open neighborhoods.

[Read the construction](Paper.md) · [Lean theorem](Qf.lean#L49) · [Definitions](ZeroSets.lean#L9)

## Why the zero sets matter

A zero set is the inverse image of zero under a continuous real-valued function. The construction first writes any subset as a countable union of countable intersections of clopen sets. For a sequence of clopen sets, assign value 0 at points belonging to all of them. Elsewhere assign 1/(j+1), where j is the first failed membership test, starting at 0.

At a nonzero value, finitely many clopen tests fix the value on a neighborhood. At a zero, passing a sufficiently long finite prefix forces every remaining possible value to be arbitrarily small. Thus the function is continuous and its zero set is exactly the intersection. Apply the construction also to the complement to obtain the cozero formulation.

## What Lean checks

* [Fan](Fan.lean), [TowerChoice](TowerChoice.lean) and [Free](Free.lean) construct the point space, neighborhood system and free ultrafilter. [Obstruction](Obstruction.lean) rules out normality. [Labels](Labels.lean) and [Result](Result.lean) establish the clopen descriptions.
* [Cuts](Cuts.lean#L30) uses Dedekind lower cuts of Lean’s rational numbers, with [open sets defined by the rational interval basis](Cuts.lean#L65). No completeness or real analysis theorem is assumed. This is a standalone model of the real line, not Mathlib’s real type.
* [ZeroSets](ZeroSets.lean#L119) proves continuity of the first-failure function and identifies its zero set. [Qf](Qf.lean) gives continuous point–closed-set separators with values in {0,1}, proves both parts of the CZ definition, and assembles the existential theorem without hypotheses. The cardinality remark in the exposition is not needed or included in the theorem.

Run `sh Round8/Fan/check.sh` from the repository root with Lean 4.28.0. The script rebuilds all nine modules and checks the axiom reports. No Mathlib, network access or external solver is needed.
