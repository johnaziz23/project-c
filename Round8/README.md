# Three results in graph coloring and topology

1. **[Single-conflict coloring](Crosses/README.md).** For K(4,n), the least number of colors is 3 for n from 5 through 16 and 4 for n = 17 and 18. [Lean statement](Crosses/Threshold.lean#L166).
2. **[Topological data analysis](Cotrees/README.md).** Every binary 1-cotree of a graph’s clique complex is cocollapsible precisely when each maximal proper triangle-closed spanning subgraph meets every triangle in an edge. [Lean statement](Cotrees/Graph.lean#L198).
3. **[General topology](Fan/README.md).** There exists a nonnormal Tychonoff Qf-space. [Lean statement](Fan/Qf.lean#L49).

## Reproduce the checks

Run from the repository root with Lean 4.28.0 and Python 3. The scripts build in separate temporary directories and compare axiom reports. The first two also run independent finite tests in Python. Those tests are not premises of the Lean proofs.

```sh
sh Round8/Crosses/check.sh
sh Round8/Cotrees/check.sh
sh Round8/Fan/check.sh
```

No Mathlib download is needed. These checks are separate from the root Lake build. The proofs use direct definitions of the objects in the questions. The pages above link to the original sources and explain how to compare them with the formal statements.

Developed with Codex and Project C. Lean verification does not establish historical priority. Please [report earlier references or discrepancies](https://github.com/johnaziz23/project-c/issues).
