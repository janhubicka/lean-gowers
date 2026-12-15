# Mathematical representations

- A `Word` is a function from natural numbers to natural numbers together with a proof that it is eventually zero. This encodes finite support, without imposing a fixed length.
- `Rank k w` asserts that every coordinate is at most k and at least one equals k. For positive k this is exactly FINₖ.
- `reduce i` subtracts i at each coordinate with truncation at zero. `Before` orders supports.
- `BlockSeq k` contains an infinite sequence of rank-k words in strict block order. The relation `B.Subseq D` says D is a block subsequence of B.
- `B.Span k w` uses evaluable coefficient words. The theorem `span_iff_finite_sums` checks equivalence to finite sums of generators and their tetris reductions. Zero coefficients omit a generator.
- The abstract model uses `Alphabet k` (bounded words, including 0) as a total domain. Its total addition is capped at k on arbitrary overlapping inputs; `plus_val` proves that on block-ordered inputs this is ordinary pointwise addition. Thus no unintended capped operation enters the concrete theorem.
- Finite lists represent finite sets of conditions or prefixes. Repetitions have no effect on the universally quantified realization conditions.
- Support bounds use natural numbers, with a special convention for zero. Tails may discard additional generators to satisfy a strict coordinate bound; this suffices for largeness and diagonalization.

See `FinWords.lean`, `BlockGeometry.lean`, `Decomposition.lean` and `ConcreteModel.lean`.
