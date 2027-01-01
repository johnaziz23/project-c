from itertools import permutations,product,combinations
from collections import Counter

def canonical(g):
    # Sort vertices by degree, break all ties by full enumeration.
    d=list(map(lambda m:bin(m).count("1"),g))
    groups=[[j for j,a in enumerate(d) if a==b] for b in sorted(set(d))]
    def candidates():
        for a in product(*(permutations(group) for group in groups)):
            p=sum(a,())
            bit=[0]*len(g)
            for j,v in enumerate(p): bit[v]=1<<j
            yield tuple(sum(bit[v] for v in p if row>>v&1) for row in (g[i] for i in p))
    return min(candidates())

def extend(old):
    return {canonical(tuple(x|((s>>i&1)<<len(g)) for i,x in enumerate(g))+(s,))
            for g in old for s in range(1<<len(g))}

def connected(g):
    a=1
    for _ in g:
        for i,x in enumerate(g):
            if a>>i&1: a|=x
    return a+1==1<<len(g)

def test(g):
    n=len(g)
    E={(i,j):1<<h for h,(i,j) in enumerate((e for e in combinations(range(n),2) if g[e[0]]>>e[1]&1))}
    tri=[sum(E[e] for e in combinations(q,2)) for q in combinations(range(n),3)
         if all(e in E for e in combinations(q,2))]
    allbits=(1<<len(E))-1
    # Enumerate maximal proper flats by growing minimal complements from each edge.
    seen=set()
    def grow(s):
        if s in seen: return
        seen.add(s)
        for t in tri:
            if (s&t) and not ((s&t)&((s&t)-1)):
                u=t&~s
                grow(s|(u&-u))
                grow(s|(u&(u-1)))
                return
        flat.add(s)
    flat=set()
    for a in E.values(): grow(a)
    minimal=[s for s in flat if not any(t!=s and t&s==t for t in flat)]
    bad=any(t&s==t for s in minimal for t in tri)
    # Independent: enumerate ALL masks with no legal first move by inclusion
    # in a Boolean array, compute binary rank of every such nonempty mask.
    rows={a:sum(1<<j for j,t in enumerate(tri) if t&a) for a in E.values()}
    def failure():
        for s in range(1,allbits+1):
            if any((s&t) and not ((s&t)&((s&t)-1)) for t in tri): continue
            piv={}
            while s:
                v=rows[s&-s]
                while v and v.bit_length() in piv: v^=piv[v.bit_length()]
                if not v: break
                piv[v.bit_length()]=v
                s&=s-1
            else: return True
        return False
    assert bad==failure(),g
    return bad

G={()}
for n in range(1,8):
    G=extend(G)
    counts=Counter(test(g) for g in G if connected(g))
    print(n,len(G),sum(counts.values()),counts[True])
    assert sum(counts.values())==[0,1,1,2,6,21,112,853][n]
    assert counts[True]==(8 if n==7 else 0)
