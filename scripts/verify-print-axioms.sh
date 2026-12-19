#!/usr/bin/env bash
set -euo pipefail

repository_root=$(cd "$(dirname "$0")/.." && pwd)
cd "$repository_root"

out=$(lake env lean --stdin <<'LEAN'
import Solution
#print axioms Erdos827.erdos_827.variants.n_four_le
#print axioms Erdos827.n_four_ge_seven
#print axioms Erdos827.seven_le_n_four_and_n_four_le_nine
LEAN
)

echo "=== RAW #print axioms OUTPUT ==="
echo "$out"
echo "================================"

python3 - "$out" <<'PY'
import re
import sys

text = sys.argv[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
expected_decls = [
    "Erdos827.erdos_827.variants.n_four_le",
    "Erdos827.n_four_ge_seven",
    "Erdos827.seven_le_n_four_and_n_four_le_nine",
]
for decl in expected_decls:
    pattern = rf"'{re.escape(decl)}' depends on axioms: \[(.*?)\]"
    m = re.search(pattern, text)
    if not m:
        print(f"error: missing #print axioms line for {decl}", file=sys.stderr)
        raise SystemExit(1)
    axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
    if not axioms.issubset(allowed):
        print(f"error: disallowed axioms for {decl}: {sorted(axioms - allowed)}", file=sys.stderr)
        raise SystemExit(1)
    if axioms != allowed:
        print(f"note: {decl} uses strict subset {sorted(axioms)}")
print("AXIOM_CHECK_OK: all 3 theorems depend strictly on", sorted(allowed))
PY
