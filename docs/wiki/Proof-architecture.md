# Proof architecture

The mathematical proof separates the combinatorial induction from the geometry of FINₖ. This allows each lemma to be read without unfolding the support bookkeeping.

1. **Largeness.** Given a large set and finitely many colours, refine to a subspace on which a colour class remains large. Countably many successive decisions and diagonalization create a large shift-colouring.
2. **Insensitivity (positive lower rank).** Transport the induction hypothesis from rank k−1. First obtain exact constancy on ordered lower-rank tails by stabilization and threshold thinning. Apply the lemma to both colourings. Padding and a lower-rank append operation produce the two local insensitivities. At rank one this step is vacuous.
3. **Finite pairing.** Suppose no finite witness list works. For every coordinate bound, choose a later full block that defeats every witness up to that bound. Pair successive chosen blocks. Largeness yields an element in the paired subspace that realizes prescribed shift-colours. Split its last unreduced pair. The initial part is full rank and belongs to the candidate list at the corresponding stage; discard the lower-rank suffix using local original-colour insensitivity. This contradicts the choice of the next block.
4. **Claim 1.** Choose finite witnesses first. Largeness supplies a later block realizing the shifts of every translated prefix. One witness then fixes all prescribed shift-colours.
5. **Two selections.** First build a sequence on whose finite sums, including reductions and zero, the shift-colour is constant. Local shift insensitivity handles the proper nonzero reductions. Second choose a sequence realizing the constant shift-colour; split any resulting sum at its last unreduced generator and discard the lower-rank suffix.
6. **Induction.** The concrete lower-rank transport uses only the theorem at rank k−1. The proof works with arbitrary `Fin r` throughout; restricting the final colouring to words of rank k establishes the exact relative theorem.

The paper-facing proof and rank induction are in `Gowers/Exact.lean`; the reusable combinatorial arguments and block geometry are in the preceding modules.
