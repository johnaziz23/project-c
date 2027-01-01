# When is every binary 1-cotree cocollapsible?

[Ondřej Draganov’s thesis, §5.5, p. 126](https://research-explorer.ista.ac.at/download/18979/19000/Thesis.pdf#page=144) asks for a graph-theoretic classification. The result below applies to finite simple graphs, including disconnected ones.

Call a spanning subgraph **triangle-closed** if whenever it contains two edges of a triangle of the original graph, it also contains the third.

**Criterion.** Every binary 1-cotree in the clique complex is cocollapsible if and only if every inclusion-maximal proper triangle-closed spanning subgraph contains at least one edge of each original triangle.

[Lean theorem](Graph.lean#L198) · [Graph and clique faces](Graph.lean#L10) · [Binary independence](Graph.lean#L97) · [Cocollapse sequences](Graph.lean#L126)

## Proof

A 1-cotree is a set of edges whose rows in the edge-by-triangle boundary matrix are linearly independent over the binary field. A dependence is therefore a nonempty subset meeting each triangle in an even number of edges.

Start with a spanning subgraph missing just the cotree. Each cocollapse adds a missing edge and a triangle containing it whose other two edges are present. That triangle cannot already have been used: all edges of a used triangle are present. A sequence succeeds when it restores all edges.

Suppose the criterion on maximal subgraphs holds. If the procedure stops early, the present subgraph is proper and triangle-closed. Enlarge it to a maximal proper triangle-closed subgraph. In each triangle it contains at least one edge by hypothesis and cannot contain exactly two by closedness. Its missing edges therefore meet each triangle zero or two times. They form a nonempty dependence inside the original cotree, a contradiction.

Conversely, take a maximal proper triangle-closed subgraph missing a whole triangle. No cocollapse can start. If its missing edges contain a dependence, the complement of that dependence is itself proper and triangle-closed, and contains our subgraph. By maximality the dependence would consist of all missing edges. But these meet the missed triangle three times, not evenly. Thus the missing edges are a cotree that cannot be cocollapsed.

## What Lean checks

[Graph.lean](Graph.lean) takes an arbitrary adjacency table on n labeled vertices. Reading only entries i < j represents each possible undirected edge once and omits loops. A face consists of the actual edges (i,j), (j,k), (i,k) for i < j < k. The coboundary of a binary coefficient vector evaluates on each face by XOR of its three entries. A cotree admits only the zero vector in this kernel when coefficients are supported on the chosen edges. The proof also tracks previously used triangles during cocollapse. It reduces these definitions to the [finite triple-system theorem](Triangle.lean) and translates its maximality condition back to present spanning subgraphs. No recognition-time bound is claimed.

Run `sh Round8/Cotrees/check.sh` with Lean 4.28.0 and Python 3 from the repository root. In addition to the Lean proofs, [check.py](check.py) compares the criterion against binary elimination on stuck edge sets for every connected graph through seven vertices up to isomorphism. It reproduces the thesis counts: none fail through six vertices and eight of 853 fail at seven.
