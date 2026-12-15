# Verification and proof boundaries

The build uses Lean 4.35.0-rc3 and no external packages. The strict verification script performs a clean build with warnings treated as errors, checks module reachability, audits all visible project declarations for transitive axiom dependencies, and replays the imported environment in a fresh kernel.

The only accepted axioms are `propext`, `Classical.choice`, and `Quot.sound`. The audit separately prints the dependencies of the concrete main theorems, the finite pairing lemma, Claim 1, the insensitivity argument, and the finite-sum equivalence. There are no intentionally unfinished proof declarations. The audit inventory does not include inaccessible private declarations separately; kernel replay checks the environment.

## Local verification record

On 15 December 2026, the proof snapshot [1d5e106](https://github.com/janhubicka/lean-gowers/commit/1d5e1062ab9e218d863b2c925c7b250209d3fa57) passed the clean build, eight-module reachability check, transitive axiom audit of 699 visible project declarations, and fresh kernel replay. The named endpoints use only the three classical axioms listed above. The concrete paper statement wrappers for Facts 3–5 and Lemma 7 are included in this audit. This records a local check; no passing hosted CI run or author acceptance is asserted.

## Correspondence boundaries

The public concrete theorem is the full relative finite-colour FINₖ theorem, not a theorem about an assumed block model. The geometric model and its lower-rank fields are constructed, rather than postulated.

The following differences from the manuscript are deliberate:

- The abstract proof extends colouring functions to all bounded words. Right insensitivity is formulated with an arbitrary prefix and a subsequent full block; it is proved in this stronger form by padding.
- Lower-rank constancy and shift insensitivity are eventual (with a support threshold depending on the prefix), rather than exact on every ordered extension. The two selections take the required thresholds into account.
- The finite pairing lemma uses a list of full-block candidates with bounded support, and states the colour equality for ordered sums. In the concrete geometry the ordering of the prefixes follows from the hypotheses; the finite witness argument does not assume the former direct-pairing claim.
- The rank induction applies directly to `Fin r`; there is no reduction to two colours.

The hidden discussion of earlier proofs and optional tree formulations are outside the companion's scope. This is a classical formalisation, not a reverse-mathematical strength analysis. No claim of author-approved statement correspondence or a tagged arXiv release is made yet.
