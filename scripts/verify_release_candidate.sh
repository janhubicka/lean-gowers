#!/usr/bin/env bash
# No cached project artifacts are trusted.
set -euo pipefail
cd "$(dirname "$0")/.."
lake clean
logdir=.lake/gowers-release-audit
rm -rf "$logdir"
mkdir -p "$logdir"
lake env lean --version | tee "$logdir/toolchain.log"
python3 scripts/check_module_graph.py | tee "$logdir/module-graph.log"
lake build 2>&1 | tee "$logdir/build.log"
lake env lean -DwarningAsError=true scripts/AxiomAudit.lean 2>&1 | tee "$logdir/axioms.log"
lake env leanchecker --fresh --verbose Gowers 2>&1 | tee "$logdir/kernel-replay.log"
echo "All verification gates passed." | tee "$logdir/status.log"
