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

## Preparing an arXiv companion

When the author has reviewed the correspondence, tag the exact checked source revision. To produce a source archive from that tag, run `git archive --format=zip --prefix=lean-gowers/ -o lean-gowers.zip <tag>`. Supply the archive alongside the article as appropriate. All proof sources, build configuration, documentation and verification scripts are version-controlled. Generated .olean files and the toolchain itself should not be included. The archive is reproducible with the pinned toolchain; it is not intended to be a standalone Lean compiler distribution.
