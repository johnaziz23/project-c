# Where does the single-conflict chromatic number of K(4,n) change?

**At n = 17.** Casselgren and Eriksson [list 5 through 18 as unknown after Corollary 3.4](https://arxiv.org/pdf/2509.13913#page=8). The value is 3 for 5 through 16, and 4 for 17 and 18. The proof also recovers the neighboring known bounds.

[Proof and 17-row certificate](Paper.md) · [Definitions](Threshold.lean#L10) · [Lean theorem](Threshold.lean#L166)

Each edge of the complete bipartite graph has a pair of forbidden local colors, one at each endpoint. A coloring must avoid matching both ends of any such pair. The chromatic number is the least positive palette size that works for every assignment of forbidden pairs.

* With three colors there are 81 assignments to the left part. One right vertex can rule out at most five. Sixteen cannot rule out all 81, but seventeen can. [Crosses.lean](Crosses.lean) checks both bounds. [The three-color equivalence](Threshold.lean#L60) translates the word representation to the edge definition in both directions.
* [One or two colors fail](Threshold.lean#L78) already with four right vertices. [Four suffice](Threshold.lean#L135) below 256: choose a left word different from every forbidden left row. At each right vertex at least one edge is then harmless, leaving at most three forbidden colors.
* [K4n.threshold](Threshold.lean#L166) proves the least positive palette size for 4 ≤ n ≤ 255. The answer does not rely on external coloring bounds.

Run `sh Round8/Crosses/check.sh` from the repository root using Lean 4.28.0 and Python 3. The script compiles the proof from scratch and checks its axiom reports. A separate Python test compares the certificate with the paper and Lean source and enumerates all 6,561 possible rows. No Mathlib or network access is needed.
