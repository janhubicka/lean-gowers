# lean-gowers

Lean 4 companion to Jan Hubička's *A combinatorial proof of Gowers's FINₖ theorem*.

[Reader's guide](docs/wiki/README.md) · [GitHub Wiki](https://github.com/janhubicka/lean-gowers/wiki)

## The theorem

Import `Gowers`. The two public endpoints are:

- `Gowers.Concrete.gowers_fin`: every finite colouring of FINₖ has an infinite monochromatic block subsequence of any prescribed infinite block sequence.
- `Gowers.Concrete.gowers_fin_absolute`: the ordinary statement, without a prescribed sequence.

The `k` and `r` parameters are arbitrary positive natural numbers. The proof uses `Fin r` colours directly throughout the rank induction. The concrete finite-sum interpretation is checked by `Gowers.Concrete.BlockSeq.span_iff_finite_sums`. There are no remaining abstract model assumptions in the public theorem.

## Build and verify

Install [elan](https://github.com/leanprover/elan) and use the exact toolchain in `lean-toolchain` (Lean 4.35.0-rc3). There are no external Lake dependencies, including Mathlib.

```sh
lake build
bash scripts/verify_release_candidate.sh
```

The latter checks a clean source build, import reachability, the transitive axiom dependencies of all visible project declarations, and fresh kernel replay. It records logs in `.lake/gowers-release-audit/`. See the [verification guide](docs/wiki/Verification-and-proof-boundaries.md).

## Organization

| Module | Purpose |
| --- | --- |
| `Gowers.FinWords` | Finitely supported words, norm, order and reductions |
| `Gowers.BlockGeometry` | Block sequences, evaluation, substitution, tails and diagonalization |
| `Gowers.Combinatorial` | Largeness, shift-colourings, lower-rank stabilization, finite witnesses and Baumgartner's selections |
| `Gowers.Decomposition` | Finite sums and last-unreduced-block/pair decompositions |
| `Gowers.ConcreteModel` | Concrete realization of the abstract block-space interface |
| `Gowers.LowerGeometry` | Lower-rank transport, padding, induction and public theorem |
| `Gowers.PaperStatements` | Concrete statements of Facts 3–5 and Lemma 7 |

For the correspondence with the paper, see [Formalised statements](docs/wiki/Formalised-statements.md). The development uses some equivalent or stronger intermediate bookkeeping formulations; it does not claim a line-by-line formalisation.

## AI disclosure and licence

The original mathematical proof was obtained by Jan Hubička without AI assistance. The Lean development was prepared with assistance from OpenAI's ChatGPT 6.2 (Sol and Astra), building on the existing formalization in the manuscript repository. AI assisted with Lean definitions, proofs, the revised finite-witness argument, verification scripts and documentation. Lean's kernel checks the resulting declarations. The author remains responsible for the mathematical statements and their correspondence with the paper.

The software is licensed under [Apache-2.0](LICENSE), following the setup of lean-BANANA. The article is separate. Cite the article and the exact software revision (see [CITATION.cff](CITATION.cff)).

This is a release candidate for the arXiv companion; no final release tag or author acceptance is asserted.
