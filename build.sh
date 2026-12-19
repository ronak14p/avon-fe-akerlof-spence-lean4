#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source ./env.sh
lean --version
lake build
python3 audit.py generate
lake env lean Audit.lean > axioms.txt
lake env lean Statements.lean > statements.txt
python3 verify.py | tee verification.txt
tectonic -C -Z deterministic-mode --keep-logs main.tex >.lake/typeset.log 2>&1 || {
    tail -40 .lake/typeset.log >&2
    exit 1
}
if grep -E 'Overfull|Underfull|Warning|Missing character|undefined references' main.log; then
    exit 1
fi
mv main.log .lake/main.log
python3 audit.py
sha256sum --check SHA256SUMS.txt
