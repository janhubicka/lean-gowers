# Formalised statements

The crosswalk uses the manuscript's numbering as of 15 December 2026. Declaration names, rather than mutable line numbers, are the authoritative endpoints.

| Article | Lean | Scope |
| --- | --- | --- |
| Theorem 1 | `Gowers.Concrete.gowers_fin` in [LowerGeometry](https://github.com/janhubicka/lean-gowers/blob/main/Gowers/LowerGeometry.lean) | Concrete relative theorem for all positive ranks and all positive finite colour counts |
| Block substitution, lifting, eventual tails | `BlockSeq.eval_comp`, `BlockSeq.lift`, `BlockSeq.diagonal` in [BlockGeometry](https://github.com/janhubicka/lean-gowers/blob/main/Gowers/BlockGeometry.lean) | Concrete geometry and coefficient words |
| Definition of span | `BlockSeq.span_iff_finite_sums` in [Decomposition](https://github.com/janhubicka/lean-gowers/blob/main/Gowers/Decomposition.lean) | Equivalence with finite sums of reductions |
| Facts 3–5 | `Gowers.Concrete.Paper.large_eventual`, `large_above`, `large_finite_cover` in [PaperStatements](https://github.com/janhubicka/lean-gowers/blob/main/Gowers/PaperStatements.lean) | Concrete eventual-subsequence, above-prefix and finite-cover statements |
| Lemma 7 | `Gowers.Concrete.Paper.large_shift_exists` | Concrete large shift-colouring on bounded words, with original colour domain FINₖ and ordinary pointwise addition |
| Lemma 9 | `lower_diagonal`, `lower_stabilize` | Eventual constancy with a support threshold; variant of the exact printed statement |
| Lemma 10 | `lower_insensitivity`, `padding_decomp`, `lowerGeometry` | Large shift-colouring and original-colour tail removal, eventual shift insensitivity |
| Lemma 11 | `finite_pairing`, `BlockSeq.paired_decomp` | Finite witnesses, in an abstract model realized by finite words; uses a stronger right-insensitivity hypothesis and support-bounded candidate lists |
| Claim 1 | `pairing` | Arbitrarily late full-rank block fixing a given finite list of shift-colours; derived from finite witnesses |
| Baumgartner's selections | `all_reductions`, `first_selection`, `second_selection`, `baumgartner` | First makes shift-colour constant; second realizes it in original colouring |
| Rank induction | `rank_one`, `step_theorem`, `gowers_induction`, `gowers_fin` | Uses lower-rank theorem only for lower-rank stabilization. No finite Gowers theorem or ultrafilter black box. |

Prefixes omitted in this table are `Gowers.` for the abstract lemmas and `Gowers.Concrete.` for concrete geometry. All modules are imported through `Gowers.lean`.
