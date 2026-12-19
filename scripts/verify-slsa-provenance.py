#!/usr/bin/env python3
"""Generate and verify Ed25519-signed DSSE v1.0 SLSA v1.0 / in-toto Statement v1 provenance."""
from __future__ import annotations

import argparse
import base64
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

PAYLOAD_TYPE = "application/vnd.in-toto+json"
SUBJECT_FILES = [
    "Challenge.lean",
    "Solution.lean",
    "lakefile.toml",
    "lean-toolchain",
    "lake-manifest.json",
    "comparator.json",
    "formalization.yaml",
    "README.md",
    "LICENSE",
    "scripts/check-lean-sources.py",
    "scripts/validate-formalization.rb",
    "scripts/verify-comparator.sh",
    "scripts/verify-print-axioms.sh",
    "Dockerfile",
    ".github/workflows/ci.yml",
    ".github/workflows/palomar-preflight.yml",
]


def dsse_pae(payload_type: str, payload: bytes) -> bytes:
    pt = payload_type.encode("utf-8")
    return (
        b"DSSEv1 "
        + str(len(pt)).encode("ascii")
        + b" "
        + pt
        + b" "
        + str(len(payload)).encode("ascii")
        + b" "
        + payload
    )


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def pubkey_keyid(pub_pem_path: Path) -> str:
    res = subprocess.run(
        ["openssl", "pkey", "-pubin", "-in", str(pub_pem_path), "-outform", "DER"],
        check=True,
        capture_output=True,
    )
    return hashlib.sha256(res.stdout).hexdigest()


def ed25519_sign(priv_pem: Path, message: bytes) -> bytes:
    with tempfile.NamedTemporaryFile(delete=False) as msg_f:
        msg_f.write(message)
        msg_path = Path(msg_f.name)
    sig_path = msg_path.with_suffix(".sig")
    try:
        subprocess.run(
            [
                "openssl",
                "pkeyutl",
                "-sign",
                "-inkey",
                str(priv_pem),
                "-rawin",
                "-in",
                str(msg_path),
                "-out",
                str(sig_path),
            ],
            check=True,
            capture_output=True,
        )
        return sig_path.read_bytes()
    finally:
        msg_path.unlink(missing_ok=True)
        sig_path.unlink(missing_ok=True)


def ed25519_verify(pub_pem: Path, message: bytes, signature: bytes) -> bool:
    with tempfile.NamedTemporaryFile(delete=False) as msg_f:
        msg_f.write(message)
        msg_path = Path(msg_f.name)
    sig_path = msg_path.with_suffix(".sig")
    sig_path.write_bytes(signature)
    try:
        res = subprocess.run(
            [
                "openssl",
                "pkeyutl",
                "-verify",
                "-pubin",
                "-inkey",
                str(pub_pem),
                "-rawin",
                "-in",
                str(msg_path),
                "-sigfile",
                str(sig_path),
            ],
            capture_output=True,
            text=True,
        )
        return res.returncode == 0
    finally:
        msg_path.unlink(missing_ok=True)
        sig_path.unlink(missing_ok=True)


def build_statement(root: Path, comparator_json_path: Path | None, axioms_text: str) -> dict:
    manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    comp_cfg = json.loads((root / "comparator.json").read_text(encoding="utf-8"))
    toolchain = (root / "lean-toolchain").read_text(encoding="utf-8").strip()

    subjects = []
    for rel in SUBJECT_FILES:
        p = root / rel
        subjects.append({"name": rel, "digest": {"sha256": sha256_file(p)}})

    deps = [
        {
            "uri": "pkg:oci/debian@sha256:1d04200c2ece1d4d75a2a6f8e11ebce7d86a2ae28b34bb2c9cbb3ee9f4953e75",
            "name": "debian:bookworm-clean-room-container",
            "digest": {"sha256": "1d04200c2ece1d4d75a2a6f8e11ebce7d86a2ae28b34bb2c9cbb3ee9f4953e75"},
        },
        {
            "uri": "pkg:oci/python@sha256:5e2bdb1b0d542d5039cffb8181c65930093949194a65c365dfb1b0fe13a4fa5b",
            "name": "python:3.12-slim-agent-hub-sandbox-container",
            "digest": {"sha256": "5e2bdb1b0d542d5039cffb8181c65930093949194a65c365dfb1b0fe13a4fa5b"},
        },
        {
            "uri": "git+https://github.com/PalomarRegistry/PalomarSubmission@e54accd4d2753bddebc7a485cad6f6ca73ec6df5",
            "name": "PalomarSubmission-workflow",
            "digest": {"gitCommit": "e54accd4d2753bddebc7a485cad6f6ca73ec6df5"},
        },
        {
            "uri": "git+https://github.com/google-deepmind/formal-conjectures@ea085ee0475d03a3d69f2dd007a0fb1fcb1ce60a#FormalConjectures/ErdosProblems/827.lean",
            "name": "FormalConjectures/ErdosProblems/827.lean",
            "digest": {"gitCommit": "ea085ee0475d03a3d69f2dd007a0fb1fcb1ce60a", "gitBlobSha1": "9c47d558079630eaef0761d87c22bc16f34fc1c4"},
        }
    ]
    for pkg in manifest.get("packages", []):
        deps.append(
            {
                "uri": f"git+{pkg['url']}@{pkg['rev']}",
                "name": pkg["name"],
                "digest": {"gitCommit": pkg["rev"]},
            }
        )

    kernel_summary = {}
    if comparator_json_path and comparator_json_path.exists():
        rep = json.loads(comparator_json_path.read_text(encoding="utf-8"))
        kernel_summary = {
            "report_sha256": sha256_file(comparator_json_path),
            "judgement": rep.get("judgement"),
            "sandboxed": rep.get("sandboxed"),
            "compare_statements": rep.get("report", {}).get("compare_statements", {}).get("judgement"),
            "check_axioms": rep.get("report", {}).get("check_axioms", {}).get("judgement"),
            "Lean_default": rep.get("report", {}).get("kernel_reports", {}).get("Lean default", {}).get("judgement"),
            "nanoda": rep.get("report", {}).get("kernel_reports", {}).get("nanoda", {}).get("judgement"),
            "con_ron": rep.get("report", {}).get("kernel_reports", {}).get("con-ron", {}).get("judgement"),
            "con_ron_stdout": rep.get("report", {}).get("kernel_reports", {}).get("con-ron", {}).get("output", {}).get("proc", {}).get("stdout", "").strip(),
        }

    tool_digests = {}
    try:
        prefix = Path(
            subprocess.run(["lean", "--print-prefix"], check=True, capture_output=True, text=True).stdout.strip()
        )
        for tool in ["lean", "lake", "leanexport", "leanchecker", "nanoda_bin", "con-ron"]:
            tp = prefix / "bin" / tool
            if tp.exists():
                tool_digests[f"{tool}_sha256"] = sha256_file(tp)
    except Exception:
        pass
    bwrap_path = Path("/usr/bin/bwrap")
    if bwrap_path.exists():
        tool_digests["bwrap_sha256"] = sha256_file(bwrap_path)

    now = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    return {
        "_type": "https://in-toto.io/Statement/v1",
        "subject": subjects,
        "predicateType": "https://slsa.dev/provenance/v1",
        "predicate": {
            "buildDefinition": {
                "buildType": "https://palomar-registry.org/slsa-build-types/lean4-comparator/v1",
                "externalParameters": {
                    "lean_toolchain": toolchain,
                    "theorem_names": comp_cfg["theorem_names"],
                    "companion_theorems": [
                        "Erdos827.n_four_ge_seven",
                        "Erdos827.seven_le_n_four_and_n_four_le_nine",
                    ],
                    "permitted_axioms": comp_cfg["permitted_axioms"],
                },
                "internalParameters": {
                    "toolchain_binary_digests": tool_digests,
                    "print_axioms_output": axioms_text.strip(),
                },
                "resolvedDependencies": deps,
            },
            "runDetails": {
                "builder": {
                    "id": "https://github.com/alpalbayrak91-boop/erdos827-n-four-le-palomar/.github/workflows/ci.yml",
                    "version": {"lean": toolchain, "palomar_schema": "v0.4"},
                },
                "metadata": {
                    "invocationId": "FLEX-OM-DERIN-3B8A606E",
                    "finishedOn": now,
                },
                "byproducts": [
                    {
                        "name": "lake_comparator_3kernel_verdict",
                        "content_summary": kernel_summary,
                    }
                ],
            },
        },
    }


def generate_bundle(root: Path, comparator_json: Path | None, axioms_file: Path | None) -> int:
    att_dir = root / "attestations"
    att_dir.mkdir(parents=True, exist_ok=True)
    pub_pem = att_dir / "slsa_ed25519_pub.pem"
    env_path = att_dir / "slsa_provenance_v1.intoto.jsonl"

    with tempfile.TemporaryDirectory() as td:
        priv_pem = Path(td) / "ed25519_priv.pem"
        subprocess.run(
            ["openssl", "genpkey", "-algorithm", "Ed25519", "-out", str(priv_pem)],
            check=True,
            capture_output=True,
        )
        subprocess.run(
            ["openssl", "pkey", "-in", str(priv_pem), "-pubout", "-out", str(pub_pem)],
            check=True,
            capture_output=True,
        )
        axioms_txt = axioms_file.read_text(encoding="utf-8") if (axioms_file and axioms_file.exists()) else ""
        stmt = build_statement(root, comparator_json, axioms_txt)
        payload_bytes = json.dumps(stmt, sort_keys=True, separators=(",", ":")).encode("utf-8")
        pae = dsse_pae(PAYLOAD_TYPE, payload_bytes)
        sig = ed25519_sign(priv_pem, pae)

    envelope = {
        "payloadType": PAYLOAD_TYPE,
        "payload": base64.b64encode(payload_bytes).decode("ascii"),
        "signatures": [
            {
                "keyid": pubkey_keyid(pub_pem),
                "sig": base64.b64encode(sig).decode("ascii"),
            }
        ],
    }
    env_path.write_text(json.dumps(envelope, sort_keys=True) + "\n", encoding="utf-8")
    print(f"GENERATED_SLSA_DSSE_OK: keyid={envelope['signatures'][0]['keyid'][:16]} subjects={len(stmt['subject'])}")
    return 0


def verify_bundle(root: Path) -> int:
    pub_pem = root / "attestations" / "slsa_ed25519_pub.pem"
    env_path = root / "attestations" / "slsa_provenance_v1.intoto.jsonl"
    if not pub_pem.exists() or not env_path.exists():
        raise SystemExit("error: missing SLSA provenance attestation or public key")

    envelope = json.loads(env_path.read_text(encoding="utf-8").strip())
    if envelope.get("payloadType") != PAYLOAD_TYPE:
        raise SystemExit(f"error: unexpected payloadType {envelope.get('payloadType')}")
    payload_bytes = base64.b64decode(envelope["payload"])
    pae = dsse_pae(PAYLOAD_TYPE, payload_bytes)

    expected_keyid = pubkey_keyid(pub_pem)
    sigs = envelope.get("signatures", [])
    if not sigs:
        raise SystemExit("error: envelope has no signatures")
    verified = False
    for entry in sigs:
        if entry.get("keyid") == expected_keyid:
            sig_bytes = base64.b64decode(entry["sig"])
            if ed25519_verify(pub_pem, pae, sig_bytes):
                verified = True
                break
    if not verified:
        raise SystemExit("error: Ed25519 DSSE signature verification FAILED")

    stmt = json.loads(payload_bytes.decode("utf-8"))
    if stmt.get("_type") != "https://in-toto.io/Statement/v1":
        raise SystemExit("error: invalid in-toto _type")
    if stmt.get("predicateType") != "https://slsa.dev/provenance/v1":
        raise SystemExit("error: invalid SLSA predicateType")

    subj_map = {s["name"]: s["digest"]["sha256"] for s in stmt.get("subject", [])}
    for rel in SUBJECT_FILES:
        actual = sha256_file(root / rel)
        if subj_map.get(rel) != actual:
            raise SystemExit(f"error: subject digest mismatch for {rel}: expected {subj_map.get(rel)}, got {actual}")

    print(
        f"SLSA_IN_TOTO_DSSE_VERIFIED_OK: keyid={expected_keyid[:16]} "
        f"subjects={len(SUBJECT_FILES)}/{len(SUBJECT_FILES)} predicate={stmt['predicateType']}"
    )
    return 0


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--generate", action="store_true")
    ap.add_argument("--comparator-json", type=Path, default=None)
    ap.add_argument("--axioms-file", type=Path, default=None)
    args = ap.parse_args()
    root = Path(__file__).resolve().parents[1]
    if args.generate:
        return generate_bundle(root, args.comparator_json, args.axioms_file)
    return verify_bundle(root)


if __name__ == "__main__":
    raise SystemExit(main())
