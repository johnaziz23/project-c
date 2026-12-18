# Two conjectures from the OEIS

18 December 2026 · AI-assisted proofs · [Reader’s Lean checks](CheckOEIS.lean)

These proofs concern two entries in the *On-Line Encyclopedia of Integer Sequences*. The links to source snapshots below use the OEIS Foundation’s [18 December data](https://github.com/oeis/oeisdata/commit/f18a7c94008e535ffaad9ba958205dc95e3faf75). Both entries explicitly label the assertions as conjectures. Both had earlier public solutions. See the [priority review](PRIORITY.md).

## A381803 · A missing residue

[OEIS entry](https://oeis.org/A381803) · [Conjecture snapshot](https://github.com/oeis/oeisdata/blob/f18a7c94008e535ffaad9ba958205dc95e3faf75/seq/A381/A381803.seq) · [Lean proof](ProjectC/Radical.lean)

**Prior work.** [michaelreaton](https://github.com/michaelreaton/lean-proofs/tree/8ff52ab0a66220665a952c56221bdc9fbbf6feca/prime-support) gave the same witness on 14 December 2026.

Michael De Vlieger conjectured on 13 December 2026 that every positive integer $n$ which is neither squarefree nor a prime power has a positive count in A381803. The input condition is [A126706](https://oeis.org/A126706). We seek a residue sharing a factor with $n$ which no positive integer $k$ with $\operatorname{rad}(k)\mid n$ can represent. Here the radical is the product of the distinct prime factors. The represented residues are [A381801](https://oeis.org/A381801).

**Witness.** Choose any prime $p$ with $p^2\mid n$. Since $n$ is not a prime power, $n>p^2\ge 2p$. Use $r=n-p$. This lies strictly between $p$ and $n$ and is divisible by $p$.

If $k$ represented $r$, then $n\mid k+p$. Every prime factor of $k$ would divide $n$, hence also $k+p$ and therefore $p$. Thus $k$ is a power of $p$, and $p\mid k$. The possibility $k=p$ is excluded because $p<r<n$. Every remaining possibility has $p^2\mid k$. But $p^2\mid n\mid k+p$ would now imply $p^2\mid p$, a contradiction.

This argument only requires $p^2\mid n$ and $n>2p$. The theorem `witness` proves this stronger form. The theorem `A381803` proves positivity of the specified count.

## A401860 · Four progressions of failures

[OEIS entry](https://oeis.org/A401860) · [Conjecture snapshot](https://github.com/oeis/oeisdata/blob/f18a7c94008e535ffaad9ba958205dc95e3faf75/seq/A401/A401860.seq) · [Lean proof](ProjectC/Triangular.lean)

**Prior work.** [dumbjack](https://github.com/dumbjack/oeis-a401860-proof/tree/8bf883f9f347a9296e862f0f825838c0483c7be8) proved the result on 2 December 2026 for five classes modulo 49, including all four below.

Alex Ratushnyak’s sequence asks for the least positive $k$ making one of $n+k,nk$ square and the other triangular, in either order. Failure is recorded as $-1$. The conjecture is that failures occur infinitely often. The companion [A402168](https://oeis.org/A402168) already notes modular arguments for its first 17 entries. The following uniform calculation gives four entire progressions, each containing one of those entries.

**Theorem.** Every positive $n$ congruent to $13,20,34$ or $41$ modulo $49$ fails.

**Proof.** Write $a^2$ for the square and $b(b+1)/2$ for the triangular number. Put $z=2b+1$. Eliminating $k$ in the two orders gives, respectively,

$$
z^2-8na^2=1-8n^2,\qquad nz^2-8a^2=n(8n+1).
$$

Each listed $n$ is $-1$ modulo $7$. Either equation forces $z^2+a^2$ to vanish modulo $7$. Since the squares modulo $7$ are $0,1,2,4$, this requires both $z$ and $a$ to be multiples of $7$. The left sides must therefore vanish modulo $49$. The right sides never do.

| n mod 49 | First right side mod 49 | Second right side mod 49 |
|---:|---:|---:|
| 13 | 21 | 42 |
| 20 | 35 | 35 |
| 34 | 14 | 21 |
| 41 | 28 | 14 |

In particular $49t+13$ fails for every nonnegative integer $t$. This proves infinitude. Lean checks the equivalent equations directly over the residues modulo $49$ with `decide +kernel`, then proves the result for unbounded natural numbers.

## Reproduce

From the repository root, with Elan and Git installed, run

```sh
lake exe cache get
lake build ProjectC.Radical ProjectC.Triangular
lake env lean CheckOEIS.lean
lake env leanchecker --fresh --verbose ProjectC.Radical
lake env leanchecker --fresh --verbose ProjectC.Triangular
```

The reader’s checks use only ordinary arithmetic predicates in the statements. They give an explicit missing residue existence theorem and a failure above every proposed bound. The original entry numbers and definitions are credited to the OEIS and its contributors. No OEIS endorsement or update is implied.
