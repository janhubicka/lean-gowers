# Formalised statements

The [paper's](https://arxiv.org/abs/2612.25362) validation marks link to the corresponding concrete declarations.
The declaration names are authoritative; the paper pins a checked source revision.

| Article | Lean declaration | Module |
| --- | --- | --- |
| Theorem 1 | `gowers_fin_exact` | Exact |
| Block substitution, lifting, eventual tails | `BlockSeq.eval_comp`, `BlockSeq.lift`, `BlockSeq.diagonal` | BlockGeometry |
| Definition of span | `BlockSeq.span_iff_finite_sums` | Decomposition |
| Facts 3–5 | `large_eventual`, `large_above`, `large_finite_cover` | PaperStatements |
| Lemma 7 | `large_shift_exists` | PaperStatements |
| Lemma 9 | `tails_constant` | Exact |
| Lemma 10 | `lemma10` | Exact |
| Lemma 11 | `lemma11` | Exact |
| Claim 1 | `claim1` | Exact |
| Baumgartner's selections | `first_selection_exact`, `second_selection_exact`, `baumgartner_exact` | Exact |
| Rank induction | `induction_exact` | Exact |

The declarations in Exact and PaperStatements are in the namespace
`Gowers.Concrete.Paper`. The finite-sum and block geometry declarations are
in `Gowers.Concrete`. Every production module is imported through `Gowers.lean`.

The exact induction uses rank k−1 only to prove lower-tail constancy; the
two selections use the local hypotheses of Lemmas 10 and 11. The ordinary
non-relative theorem is `Gowers.Concrete.Paper.gowers_fin_absolute_exact`.
