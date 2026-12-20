# Priority review

18 December 2026

Lean checks the formal statements. Historical priority requires separate evidence. The dates below are the dates recorded in the linked public repositories, in UTC.

## Rainio’s Conjecture 4.3

[Original article](https://doi.org/10.1007/s40627-022-00092-5) · [Project C proof, 18 December](https://github.com/johnaziz23/project-c/commit/6359bed447f23fdee703c62f9cda65b1ff2cd138)

We found no earlier proof of the ordered annulus comparison. We searched by author, title, conjecture number, DOI and mathematical terms including annulus rotation, cross-ratio and Möbius metric. We reviewed web and preprint search results, [OpenAlex citations](https://openalex.org/W3159376935), GitHub commits and issues, and Zenodo results. Coverage is incomplete, particularly for recent, unindexed or unpublished work. Priority remains unconfirmed.

## OEIS A381585 and A389141

Both entries ask explicit questions. We found no earlier answer to either in the sources we searched. Historical priority remains unconfirmed.

* **[A381585](Chung.md)** asks about six consecutive terms of A381581. Amiram Eldar already gave a run of five. Our contribution is the upper bound.
* **[A389141](Halving.md)** asks whether every positive integer outside the multiples of 5 has a multiple that reaches 1 under the moves of A389140. We answer this existence question. The entry also contains separate predictions about minimal multipliers, which we leave open.

The linked proofs include dated source material from the OEIS repository. We checked the entries and searched for the sequence numbers and related terms on the web and in GitHub commits and issues. We also searched GitHub repository descriptions and READMEs, OpenAlex and Zenodo by sequence number. A proof stated without an OEIS identifier could easily escape these searches.

## Removed proofs · A381803 and A401860

Our earlier description missed two public proofs that predate [our 18 December commit](https://github.com/johnaziz23/project-c/commit/385cffa668a3bf5c3fd71070c2dbbd922c463e8d). We withdraw any claim of first solution for either result.

* **A381803.** On 14 December, [michaelreaton’s prime-support project](https://github.com/michaelreaton/lean-proofs/tree/8ff52ab0a66220665a952c56221bdc9fbbf6feca/prime-support) gave the same missing residue, $n-p$, with a Lean formalization.
* **A401860.** On 2 December, [dumbjack’s Lean proof](https://github.com/dumbjack/oeis-a401860-proof/tree/8bf883f9f347a9296e862f0f825838c0483c7be8) covered the four residue classes used here and a fifth, $48$ modulo $49$.

We compared the earlier public statements with our results. We removed these two formalizations from the collection on 20 December 2026. The earlier dates establish prior work without identifying who first solved either problem.
