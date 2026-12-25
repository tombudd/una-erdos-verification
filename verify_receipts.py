#!/usr/bin/env python3
"""Verify Lean 4 proof integrity and cryptographic provenance manifest."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

sys.dont_write_bytecode = True


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_lean_source_clean(path: Path) -> None:
    text = path.read_text(encoding="utf-8")
    stripped = re.sub(r"/-.*?-/", "", text, flags=re.S)
    sorry_lines = []
    of_reduce_bool_lines = []
    for lineno, ln in enumerate(stripped.splitlines(), 1):
        code = ln.split("--", 1)[0]
        if re.search(r"\bsorry\b", code):
            sorry_lines.append((lineno, ln.strip()))
        if "ofReduceBool" in code:
            of_reduce_bool_lines.append((lineno, ln.strip()))
    assert not sorry_lines, f"Unexpected sorry in {path}: {sorry_lines}"
    assert not of_reduce_bool_lines, f"Unexpected ofReduceBool in {path}: {of_reduce_bool_lines}"


def check_lean_kernel(lean_bin: str, path: Path) -> None:
    proc = subprocess.run([lean_bin, str(path)], capture_output=True, text=True, check=False)
    assert proc.returncode == 0, f"Lean 4 verification failed for {path}:\n{proc.stdout}\n{proc.stderr}"
    assert "sorryAx" not in proc.stdout, f"sorryAx detected in {path}:\n{proc.stdout}"
    assert "ofReduceBool" not in proc.stdout, f"ofReduceBool detected in {path}:\n{proc.stdout}"


def verify_lean_entry(root: Path, entry: dict, lean_bin: str | None, run_kernel: bool) -> bool:
    rel = entry["path"]
    path = root / rel
    assert path.exists(), f"Missing Lean 4 proof file: {rel}"
    obs_sha = sha256_file(path)
    exp_sha = entry["sha256"]
    assert obs_sha == exp_sha, f"Lean file SHA-256 mismatch for {rel}: {obs_sha} != {exp_sha}"
    assert entry.get("sorry_count", 0) == 0, f"Non-zero sorry_count in manifest for {rel}"
    check_lean_source_clean(path)
    if run_kernel and lean_bin:
        check_lean_kernel(lean_bin, path)
        return True
    return False


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify UNA-1 bundle provenance manifest and Lean 4 artifacts.")
    parser.add_argument(
        "--check-prototype-lean",
        action="store_true",
        help="Also invoke the local Lean 4 kernel on all externally assisted reference prototype proofs.",
    )
    args = parser.parse_args(argv)

    root = Path(__file__).resolve().parent
    manifest = json.loads((root / "receipts" / "provenance_manifest.json").read_text(encoding="utf-8"))
    lean_bin = shutil.which("lean")

    # 1. Verify native UNA-1 Lean 4 proofs (SHA-256, static sorry/ofReduceBool check, and local Lean 4 kernel check)
    native_entries = [manifest["lean4_proof"]]
    if "erdos301_lean4_proof" in manifest:
        native_entries.append(manifest["erdos301_lean4_proof"])

    native_kernel_checked = 0
    for entry in native_entries:
        if verify_lean_entry(root, entry, lean_bin, run_kernel=True):
            native_kernel_checked += 1

    # 2. Verify externally assisted reference prototypes (strict authorship separation + deterministic runtime + SHA-256)
    proto = manifest["externally_assisted_reference_prototypes"]
    assert proto["authorship_provenance"] == "EXTERNALLY_ASSISTED_REFERENCE_PROTOTYPE"
    assert proto["native_una_authorship"] is False
    assert proto["runtime_solver_llm_invoked"] is False
    assert proto["llm_invoked"] is False
    assert proto["qwen_used"] is False

    prototype_lean_verified = 0
    prototype_kernel_checked = 0
    prototype_certs_verified = 0

    eb = proto["erdos301_divisor_block_prototype"]
    for entry in eb["lean4_proofs"]:
        if verify_lean_entry(root, entry, lean_bin, run_kernel=args.check_prototype_lean):
            prototype_kernel_checked += 1
        prototype_lean_verified += 1

    for cert in eb["certificates"]:
        cert_path = root / cert["path"]
        assert cert_path.exists(), f"Missing certificate file: {cert['path']}"
        obs_sha = sha256_file(cert_path)
        assert obs_sha == cert["sha256"], f"Certificate SHA-256 mismatch for {cert['path']}: {obs_sha} != {cert['sha256']}"
        prototype_certs_verified += 1

    ap = proto["autonomous_lean4_prover_prototype"]
    ap_paths = set()
    for entry in ap["lean4_proofs"]:
        if verify_lean_entry(root, entry, lean_bin, run_kernel=args.check_prototype_lean):
            prototype_kernel_checked += 1
        ap_paths.add(entry["path"])
        prototype_lean_verified += 1
    assert "autonomous_lean4_prover_prototype/asymptotic_density_limit.lean" in ap_paths
    assert "autonomous_lean4_prover_prototype/erdos301_asymptotic_M720.lean" in ap_paths

    cegis = ap.get("cegis_prover")
    if cegis and (root / cegis["path"]).exists():
        obs_cegis_sha = sha256_file(root / cegis["path"])
        assert obs_cegis_sha == cegis["sha256"], f"CEGIS prover SHA-256 mismatch: {obs_cegis_sha} != {cegis['sha256']}"

    dr_meta = ap["discovery_receipt"]
    dr_path = root / dr_meta["path"]
    assert dr_path.exists(), f"Missing discovery receipt: {dr_meta['path']}"
    obs_dr_file_sha = sha256_file(dr_path)
    assert obs_dr_file_sha == dr_meta["file_sha256"], (
        f"Discovery receipt file SHA-256 mismatch: {obs_dr_file_sha} != {dr_meta['file_sha256']}"
    )

    dr_data = json.loads(dr_path.read_text(encoding="utf-8"))
    assert dr_data["contribution_provenance_class"] == "EXTERNALLY_ASSISTED_REFERENCE_PROTOTYPE"
    assert dr_data["zero_llm_zero_qwen"] is True
    assert dr_data["llm_invoked"] is False
    assert dr_data["qwen_used"] is False
    assert dr_data["receipt_sha256"] == dr_meta["receipt_sha256"], (
        f"Discovery receipt internal SHA-256 mismatch: {dr_data['receipt_sha256']} != {dr_meta['receipt_sha256']}"
    )
    summary = dr_data["summary"]
    assert summary["proved_and_audited"] == dr_meta["proved_and_audited"]
    assert summary["multi_round_kernel_repairs"] == dr_meta["multi_round_kernel_repairs"]
    assert summary["refuted_by_counterexample"] == dr_meta["refuted_by_counterexample"]
    assert summary["total_conjectures"] == dr_meta["total_conjectures"]

    generated_proofs_verified = 0
    gen_dir = root / "autonomous_lean4_prover_prototype" / "generated_proofs"
    for rec in dr_data["results"]:
        if rec["status"] == "PROVED_AND_AUDITED":
            gen_path = gen_dir / Path(rec["lean_file"]).name
            assert gen_path.exists(), f"Missing generated proof: {gen_path}"
            obs_gen_sha = sha256_file(gen_path)
            assert obs_gen_sha == rec["lean_file_sha256"], (
                f"Generated proof SHA-256 mismatch for {gen_path.name}: {obs_gen_sha} != {rec['lean_file_sha256']}"
            )
            check_lean_source_clean(gen_path)
            generated_proofs_verified += 1

    assert generated_proofs_verified == dr_meta["proved_and_audited"]

    # 3. Verify additional_verified_artifacts (una1_v3_* proofs/receipts, erdos302_reference_prototype, erdos301_v11_record)
    extra = manifest.get("additional_verified_artifacts", {})
    extra_lean_verified = 0
    extra_lean_kernel_checked = 0
    for entry in extra.get("lean4_files", []):
        lpath = root / entry["path"]
        assert lpath.exists(), f"Missing additional Lean file: {entry['path']}"
        obs_sha = sha256_file(lpath)
        assert obs_sha == entry["sha256"], f"SHA-256 mismatch for {entry['path']}: {obs_sha} != {entry['sha256']}"
        check_lean_source_clean(lpath)
        extra_lean_verified += 1
        if args.check_prototype_lean and lean_bin is not None:
            res = subprocess.run([lean_bin, str(lpath)], capture_output=True, text=True, timeout=300)
            assert res.returncode == 0, f"Lean kernel failed on {entry['path']}: {res.stderr}"
            extra_lean_kernel_checked += 1

    extra_receipts_verified = 0
    for rec in extra.get("receipt_files", []):
        rpath = root / rec["path"]
        assert rpath.exists(), f"Missing receipt file: {rec['path']}"
        obs_sha = sha256_file(rpath)
        assert obs_sha == rec["sha256"], f"Receipt SHA-256 mismatch for {rec['path']}: {obs_sha} != {rec['sha256']}"
        extra_receipts_verified += 1

    total_kernel_checked = native_kernel_checked + prototype_kernel_checked + extra_lean_kernel_checked
    status_str = "PASS_PROVENANCE_VERIFIED" if total_kernel_checked > 0 else "PASS_HASHES_MATCH (Lean not run)"

    print(json.dumps({
        "status": status_str,
        "native_lean4_proofs_verified": len(native_entries),
        "native_lean4_kernel_checked": native_kernel_checked,
        "prototype_lean4_proofs_verified": prototype_lean_verified,
        "prototype_lean4_kernel_checked": prototype_kernel_checked,
        "prototype_generated_proofs_verified": generated_proofs_verified,
        "prototype_certificates_verified": prototype_certs_verified,
        "additional_lean4_files_verified": extra_lean_verified,
        "additional_lean4_kernel_checked": extra_lean_kernel_checked,
        "additional_receipt_files_verified": extra_receipts_verified,
        "discovery_receipt_sha256": dr_data["receipt_sha256"],
        "campaigns_sealed": len(manifest["fsm_campaign_merkle_tails"]),
        "runtime_solver_llm_invoked": manifest.get("runtime_solver_llm_invoked"),
        "external_ai_development_assistance": manifest.get("external_ai_development_assistance"),
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
