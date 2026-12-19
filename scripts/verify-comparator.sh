#!/usr/bin/env bash
set -euo pipefail

repository_root=$(cd "$(dirname "$0")/.." && pwd)
cd "$repository_root"

for required_command in bwrap lake lean python3; do
  if ! command -v "$required_command" >/dev/null 2>&1; then
    echo "error: $required_command is required to run lake comparator" >&2
    exit 1
  fi
done

toolchain=$(tr -d '[:space:]' < lean-toolchain)
prefix=$(lean --print-prefix)
for tool in lake leanexport leanchecker nanoda_bin con-ron; do
  if [ ! -x "$prefix/bin/$tool" ]; then
    echo "error: toolchain $toolchain does not bundle $tool" >&2
    echo "Palomar requires leanprover/lean4:v4.35.0-rc2 or later" >&2
    exit 1
  fi
done

config=$(mktemp "${TMPDIR:-/tmp}/palomar-comparator.XXXXXX")
report=$(mktemp "${TMPDIR:-/tmp}/palomar-report.XXXXXX.json")
trap 'rm -f "$config" "$report"' EXIT

python3 - comparator.json "$config" "$prefix" <<'PY'
import json
import pathlib
import sys

source, destination, prefix = sys.argv[1:]
try:
    config = json.loads(pathlib.Path(source).read_text(encoding="utf-8"))
except (OSError, UnicodeError, json.JSONDecodeError) as error:
    print(f"error: cannot read valid Comparator config {source}: {error}", file=sys.stderr)
    raise SystemExit(1)
if not isinstance(config, dict):
    print(f"error: {source} must contain one JSON object", file=sys.stderr)
    raise SystemExit(1)
if "external_kernels" in config:
    print(f"error: {source}: external_kernels is not a submitter field; Palomar rejects it", file=sys.stderr)
    raise SystemExit(1)
config.pop("enable_nanoda", None)
config["external_kernels"] = {
    "nanoda": [f"{prefix}/bin/nanoda_bin"],
    "con-ron": [f"{prefix}/bin/con-ron"],
}
pathlib.Path(destination).write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")
PY

if [ ! -f ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean" ]; then
  lake exe cache get
fi

lake comparator --config "$config" --json > "$report"
echo "=== RAW LAKE COMPARATOR 3-KERNEL JSON ==="
cat "$report"
echo "========================================="

if [ -n "${PALOMAR_JSON_OUT:-}" ]; then
  cp "$report" "$PALOMAR_JSON_OUT"
fi

python3 - "$report" <<'PY'
import json
import pathlib
import sys

rep = json.loads(pathlib.Path(sys.argv[1]).read_text(encoding="utf-8"))
if rep.get("judgement") != "accepted" or not rep.get("sandboxed"):
    print("error: comparator did not accept under bwrap sandbox:", rep.get("judgement"), rep.get("sandboxed"), file=sys.stderr)
    raise SystemExit(1)
r = rep["report"]
for step in ["resolve_dependencies", "build_challenge", "build_solution", "export_challenge", "export_solution", "compare_statements", "check_axioms"]:
    if r.get(step, {}).get("judgement") != "success":
        print(f"error: step {step} failed: {r.get(step)}", file=sys.stderr)
        raise SystemExit(1)
for kernel in ["Lean default", "nanoda", "con-ron"]:
    if r.get("kernel_reports", {}).get(kernel, {}).get("judgement") != "success":
        print(f"error: kernel {kernel} failed", file=sys.stderr)
        raise SystemExit(1)
print("COMPARATOR_3KERNEL_ACCEPTED:", {
    "sandboxed": rep["sandboxed"],
    "compare_statements": r["compare_statements"]["judgement"],
    "check_axioms": r["check_axioms"]["judgement"],
    "con_ron_stdout": r["kernel_reports"]["con-ron"]["output"]["proc"]["stdout"].strip(),
})
PY
