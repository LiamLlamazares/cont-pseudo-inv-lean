#!/usr/bin/env bash
set -euo pipefail

# Reproducible verification script for LaguerreLaplacian.
# Usage:
#   ./scripts/verify.sh            # full check: hygiene scan + lake build + #print axioms
#   ./scripts/verify.sh --no-build # skip lake build (when already built, e.g. after lean-action)

export PATH="$HOME/.elan/bin:$PATH"
ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

RUN_BUILD=1
if [[ "${1:-}" == "--no-build" ]]; then
  RUN_BUILD=0
fi

echo "==> 1. Scanning Lean sources for sorry / admit and verifying axiom isolation"
if python3 - <<'PY'
import glob, re, sys

files = sorted(["LaguerreLaplacian.lean"] + glob.glob("LaguerreLaplacian/**/*.lean", recursive=True))
bad_sorry = []
bad_axiom = []
external_axioms = []

def strip_comments(text):
    # Remove nested /- ... -/ block comments and -- line comments
    out = []
    i, n, depth = 0, len(text), 0
    while i < n:
        if depth == 0 and text[i:i+2] == '--':
            while i < n and text[i] != '\n':
                i += 1
        elif text[i:i+2] == '/-':
            depth += 1
            i += 2
        elif depth > 0 and text[i:i+2] == '-/':
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(text[i])
            elif text[i] == '\n':
                out.append('\n')
            i += 1
    return ''.join(out)

for path in files:
    code = strip_comments(open(path, encoding='utf-8').read())
    for lineno, line in enumerate(code.splitlines(), 1):
        if re.search(r'\b(sorry|admit)\b', line):
            bad_sorry.append(f"{path}:{lineno}: {line.strip()}")
        m = re.match(r'^\s*(?:private\s+|protected\s+)?axiom\s+([^\s:({]+)', line)
        if m:
            if path.startswith("LaguerreLaplacian/External/"):
                external_axioms.append(f"{path}:{lineno}: {m.group(1)}")
            else:
                bad_axiom.append(f"{path}:{lineno}: {line.strip()}")

if bad_sorry:
    print("FAIL: found sorry/admit in Lean code:", file=sys.stderr)
    for item in bad_sorry:
        print("  ", item, file=sys.stderr)
    sys.exit(1)

if bad_axiom:
    print("FAIL: found axiom outside LaguerreLaplacian/External/:", file=sys.stderr)
    for item in bad_axiom:
        print("  ", item, file=sys.stderr)
    sys.exit(1)

print(f"OK: {len(files)} Lean files scanned, 0 sorry/admit, {len(external_axioms)} tracked axioms strictly inside LaguerreLaplacian/External/.")
PY
then
  :
else
  exit 1
fi

if [[ "$RUN_BUILD" -eq 1 ]]; then
  echo "==> 2. Building project (lake build)"
  lake build
else
  echo "==> 2. Skipping lake build (--no-build)"
fi

echo "==> 3. Auditing axioms for all headline theorems (#print axioms)"
AXIOM_OUTPUT="$(lake env lean --stdin <<'EOF'
import LaguerreLaplacian
#print axioms LaguerreLaplacian.Framework.prop_convergence
#print axioms LaguerreLaplacian.Framework.prop_convergence_L2
#print axioms LaguerreLaplacian.Framework.cor_euclidean_spectrum
#print axioms LaguerreLaplacian.gaussian_inference
#print axioms LaguerreLaplacian.jump_lift_lipschitz
#print axioms LaguerreLaplacian.lem_poincare
#print axioms LaguerreLaplacian.lem_compactness
#print axioms LaguerreLaplacian.ex_centroids
#print axioms LaguerreLaplacian.thm_main
#print axioms LaguerreLaplacian.thm_main_euclidean_spectrum
#print axioms LaguerreLaplacian.thm_derivatives_unconditional
#print axioms LaguerreLaplacian.thm_derivatives_gaussian_inference_unconditional
#print axioms LaguerreLaplacian.Derivatives.tendstoUniformlyOn_discreteTarget_of_pointwise
#print axioms LaguerreLaplacian.Derivatives.ofPartition_target
#print axioms LaguerreLaplacian.Derivatives.ofPartition_target_unif
#print axioms LaguerreLaplacian.Derivatives.ofPartition_score_unif
#print axioms LaguerreLaplacian.Derivatives.ofQuadrature_target
#print axioms LaguerreLaplacian.Derivatives.ofQuadrature_target_unif
#print axioms LaguerreLaplacian.Derivatives.ofQuadrature_score_unif
#print axioms LaguerreLaplacian.thm_derivatives_unconditional_ofPartition
#print axioms LaguerreLaplacian.thm_derivatives_unconditional_ofQuadrature
#print axioms LaguerreLaplacian.thm_jumps
EOF
)"

echo "$AXIOM_OUTPUT"

if echo "$AXIOM_OUTPUT" | grep -q "sorryAx"; then
  echo "FAIL: sorryAx detected in axiom output!" >&2
  exit 1
fi

echo "==> All checks passed."
