# Chord crossings and Fourier phase

## Can slightly longer chords reduce the worst crossing count by a fixed fraction?

**No, if the mean scaled length tends to the minimum.** Label the vertices of a regular polygon cyclically from 0 to 12m−1. Draw directed chords of forward lengths from 2m to 6m−1 without repetition, with m incoming and m outgoing chords per vertex. The short band B uses every length from 2m to 3m−1 at each vertex.

For each chord count the unordered pairs of other chords that form a pairwise-crossing triple with it. Let T be the largest such count. The [Lean definitions](ShortBand.lean#L27) use strict cyclic alternation, excluding shared endpoints but allowing all three chords to pass through one point.

Let Δ be the mean of length divided by m, minus the band mean (5m−1)/(2m). For 0 ≤ Δ < 1 the [finite bound](ShortBand.lean#L361) is

$$T(G) \ge T(B)-m^4(168\sqrt{\Delta}+24/m).$$

The extra length at a vertex is at least the square of the number of missing band chords there. This gives a vertex with few deletions. At that vertex a surviving chord is close in length to a band maximizer. Moving its endpoint can change only crossings involving the vertices swept out by the move.

[As m grows and Δ tends to zero](ShortBand.lean#L493), the ratio T(G)/T(B) is eventually at least 1−ε for every ε > 0. The bound does not establish optimality without the length condition.

## Can two high-pass maximizers have the same Fourier magnitude but inequivalent phases?

**No.** Suppose Q and R maximize the integral of the fourth power among real signals with unit derivative energy and no frequencies in (−1,1). If their Fourier magnitudes agree almost everywhere, [the two signals differ only by translation and sign](FourierPhase.lean#L1479):

$$Q(t)=\sigma R(t+a)\quad\text{almost everywhere},\qquad \sigma\in\{-1,1\}.$$

The [admissible class](FourierPhase.lean#L1373) uses the Fourier definition of H¹ and angular frequency. [Phase rigidity](FourierPhase.lean#L1427) gives a continuous, strictly positive magnitude representative on both exterior rays. Equality in the convolution bound forces the phase ratio at each fixed shift to be constant. Comparing shifts far along one ray identifies a single phase law across both rays.

The theorem assumes maximizers exist and does not prove that their magnitudes must agree.

## Check both proofs

From the repository root with Lean 4.28.0 and Python 3:

```sh
lake exe cache get
lake env python3 Round6/check.py
```

The [checker](check.py) compiles each file in a fresh temporary directory, checks the axiom reports for 13 declarations and replays each module with Lean’s `leanchecker`. The [verification log](verification.txt) includes both source hashes. These checks run separately from the main library build.
