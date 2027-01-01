from itertools import product
from collections import Counter
from pathlib import Path
import re
words=list(product("012",repeat=4))
def stops(p,q,v):
    return all(any(a==b and c==y for a,b,c in zip(p,v,q)) for y in "012")
def bits(w):
    return ''.join('abc'[int(x)] for x in w)
rows=[line.split() for line in Path("rows.txt").read_text().splitlines()]
assert len(rows)==17
code=Path("Crosses.lean").read_text()
for i,(p,q) in enumerate(rows):
    assert f"| {i} => (⟨{','.join(bits(p))}⟩,⟨{','.join(bits(q))}⟩)" in code
assert "".join(Path("rows.txt").read_text().splitlines()) in Path("Paper.md").read_text().replace("\n","")
H=Counter(sum(stops(p,q,v) for p,q in rows) for v in words)
assert H[0]==0
print("coverage multiplicity",sorted(H.items()))
H=Counter(sum(stops(p,q,v) for v in words) for p,q in product(words,repeat=2))
assert max(H)==5 and sum(H.values())==81**2
print("assignment capacities",sorted(H.items()))
