# Verification and proof boundaries

The build uses Lean 4.35.0-rc3 and no external packages. The strict verification script performs a clean build with warnings treated as errors, checks module reachability, audits all visible project declarations for transitive axiom dependencies, and replays the imported environment in a fresh kernel.

The only accepted axioms are `propext`, `Classical.choice`, and `Quot.sound`. The audit separately prints the dependencies of the concrete main theorems, the finite pairing lemma, Claim 1, the insensitivity argument, and the finite-sum equivalence. There are no intentionally unfinished proof declarations. The audit inventory does not include inaccessible private declarations separately; kernel replay checks the environment.

## Correspondence boundaries

The public concrete theorem is the full relative finite-colour FINₖ theorem, not a theorem about an assumed block model. The geometric model and its lower-rank fields are constructed, rather than postulated.

The concrete statement layer matches the manuscript's local hypotheses and
conclusions. The rank induction passes through the local versions of
insensitivity, finite witnesses and both selections, not the historical
stronger hypotheses. The original colouring has domain FINₖ.
Finite sets of conditions are represented by lists (duplicates do not affect
the conditions). Shift-colourings on S(B) are represented by total functions
with irrelevant values outside S(B); `largeShiftOn_congr` verifies that
extension choice has no effect on largeness. Addition agrees with ordinary
pointwise addition whenever the supports are ordered.

For internal proof bookkeeping, tail constancy uses countable stabilization
followed by threshold thinning, finite pairing uses support-bounded candidate
lists, and the selections use finite prefix lists. These implement the
same proof steps, but are not a line-by-line transcription.

The companion covers only the FINₖ theorem in the paper. Other formulations are
outside the companion's scope. This is a classical formalisation, not a
reverse-mathematical strength analysis.
