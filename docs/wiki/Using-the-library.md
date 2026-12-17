# Using the library

Install elan and clone the companion. From the repository root run:

```sh
lake build
bash scripts/verify_release_candidate.sh
```

The toolchain is pinned to Lean 4.35.0-rc3; Lake's committed dependency manifest is empty. No Mathlib cache or extra theorem library is needed. The verification script requires Python 3 and Bash; logs are in `.lake/gowers-release-audit/`.

To use the theorem, open a Lean file in the project:

```lean
import Gowers

#check Gowers.Concrete.Paper.gowers_fin_exact
#check Gowers.Concrete.Paper.gowers_fin_absolute_exact
#check Gowers.Concrete.BlockSeq.span_iff_finite_sums
```

## Archived companion

The Lean sources accompany [arXiv:2612.25362v1](https://arxiv.org/abs/2612.25362v1) as ancillary files. The manuscript pins revision `84aa5401ad76d37eef2a552e4af660448b3a0345`. To obtain the identical checked proof files directly from Git, use `git archive --format=zip --prefix=lean-gowers/ -o lean-gowers.zip 84aa5401ad76d37eef2a552e4af660448b3a0345`. All proof sources, build configuration, documentation and verification scripts are version-controlled. Generated .olean files and the toolchain itself should not be included. The archive is reproducible with the pinned toolchain; it is not intended to be a standalone Lean compiler distribution.
