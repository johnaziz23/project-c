# Seventeen crosses determine the single-conflict threshold for K(4,n)

For the complete bipartite graph with parts of size 4 and $n$, the single-conflict chromatic number is **3 for $5\le n\le16$ and 4 for $17\le n\le18$**. These were the remaining entries identified by [Casselgren and Eriksson](https://arxiv.org/pdf/2509.13913) after Corollary 3.4.

With local tokens $0,1,2$, specify each right vertex by two words $p,q$ of length four. On the edge from left vertex $i$ forbid the pair $(p_i,q_i)$, left token first. The right vertex blocks a left assignment $x$ precisely when the set of $q_i$ with $x_i=p_i$ contains all three tokens. Otherwise it can be colored independently of every other right vertex.

Only words $q$ of multiplicity type $(2,1,1)$ can block anything. Both singleton positions have to match $p$, as does at least one of the two repeated positions. The resulting set consists of two coordinate lines through $p$ in the ternary four-dimensional grid, a cross of size $3+3-1=5$. Consequently sixteen vertices cannot block all 81 assignments.

Here are seventeen that do. Each line gives $p$ then $q$.

```
0011 0120
0100 0102
0101 1002
0102 1002
0221 1020
1011 1200
1020 0012
1022 0012
1102 0012
1111 1200
1211 0102
2000 0120
2121 1200
2200 0120
2210 0012
2212 0012
2221 1020
```

For a direct verification iterate through the 81 words, incrementing a counter if a row blocks the word. Equivalently, the following full certificate test must return true for the displayed table:

```python
from itertools import product
rows = [line.split() for line in open("rows.txt")]
assert all(any({c for a,b,c in zip(p,x,q) if a==b} == set("012")
               for p,q in rows)
           for x in product("012", repeat=4))
```

The obstruction persists for larger $n$. For the other inequalities, two tokens fail already on $K_{2,4}$ by blocking each possible left pair at one right vertex. With four tokens a right vertex can block at most one left tuple (all four edge tokens on its side must be distinct), so fewer than 256 right vertices always suffice for colorability. This completes the range. ∎
