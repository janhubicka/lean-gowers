# Gowers — Lean formalisation

This wiki accompanies Jan Hubička's [*A combinatorial proof of Gowers's FINₖ theorem*](https://arxiv.org/abs/2612.25362) (arXiv:2612.25362). It guides readers through the exact finite-colour theorem and the formalized combinatorial proof.

- [Formalised statements](Formalised-statements.md) — crosswalk to the article
- [Proof architecture](Proof-architecture.md) — rank induction, insensitivity, finite witnesses and two selections
- [Mathematical representations](Mathematical-representations.md) — words, block subsequences and finite sums
- [Verification and proof boundaries](Verification-and-proof-boundaries.md) — what Lean checks, and differences from the printed proof
- [Using the library](Using-the-library.md) — build, audit, import, and arXiv packaging
- [AI disclosure and licence](AI-disclosure-and-licence.md)
- [Publishing](Publishing.md) — maintain and publish this wiki

The public entry point is `Gowers.Concrete.Paper.gowers_fin_exact`, with ordinary classical axioms and no additional mathematical assumptions beyond those in the theorem. No Mathlib dependency is required.
