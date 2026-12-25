# Public Announcement Draft (`erdosproblems.com` / Zenodo / GitHub Release)

**Author / Architect:** Tom Budd  
**System:** UNA / UNA-1 (Weight-Independent Autonomous Reasoning & Formal Verification System)  
**Hardware:** Single local Apple Mac Studio (CPU-only, offline)  
**Verification Kernel:** Standalone Lean 4.32.2 (`Init` only — zero Mathlib, zero `sorry`, zero `ofReduceBool`/`native_decide`, standard core axioms only)

---

## What Is UNA / UNA-1?

**UNA** (architected by Tom Budd) is a local-first, **weight-independent deterministic reasoning and formal verification architecture**. **UNA-1** is UNA's primary cognitive and synthesis engine. During runtime mathematical solving and verification, UNA-1's solver and proof-checking pipeline runs offline without calling neural language models: it compiles typed deterministic verification modules, orchestrates exact rational and combinatorial solvers (`HiGHS`, `OR-Tools CP-SAT`, Python `fractions.Fraction`), verifies proofs in the **Lean 4.32.2** kernel, and records each stage in an append-only hash-chained audit log.

**AI Assistance Disclosure:** External AI assistance (Google Antigravity) was used to help architect, prototype, debug, and package the scripts, reference prototypes, documentation, and Lean certificate emitters.

---

## Verified Results

### 1. Open Erdős Problem #302 (`1/a = 1/b + 1/c` forbidden)
- **Full End-to-End Standalone Lean 4.32.2 Reference Prototype (`erdos302_reference_prototype/erdos302_record_cert.lean`, `2m 29s` Lean compile, zero Mathlib, zero `sorry`):**
  - Exact rational upper density bound proved for every `Is302Free A`: **`367,326,274,049,235,421,559 / 429,700,525,037,531,122,375 ≈ 0.85484251`** (`-0.006010` below `khanukov/erdos302`).
  - `#print axioms Erdos302Record.erdos302_upper_density_bound` → `[propext, Classical.choice, Quot.sound]`.
- **Computational Prime-Chain Bound (NOT YET End-to-End Formally Verified in Lean — `UNA1-V3-ERDOS302-WITNESS-EXPORT-14`, `P ≤ 97`, `16` prime levels, `1,089` CP-SAT witnesses, `13,607` intervals, `13m 09s` on single Mac Studio):**
  - Exact rational computational bound: **`0.84478948`** (`1200180973247617466707086748930279803636923046180321495955031896609165312299424307413 / 1420686452511592053226573022426289894527095995074473531410525778058499296984145328125`). This is not the best known bound: Bennet Luis Koch's November 2026 preprint reports `0.8303` with computer assistance and a separate Lean-checked `0.8446`, and Dmitry Khanukov's v0.3.0 preprint reports `0.8308`. This result sits below Kenta Kitamura's Lean-verified `0.8462` (`PR #6580`), `khanukov/erdos302` (`0.860852`), and Wouter van Doorn's `9/10`, and comes from a separately built pipeline.
  - **Verification Scope:** `proofs/una1_v3_erdos302_prime_chain_084479.lean` (`0.27s`) checks only the 16 rational arithmetic telescope steps and Euler-product equalities. The `1,089` per-level witnesses (exported in `receipts/una1_v3_erdos302_witness_export_14.json`, `SHA-256: 26fc724d...`) were computed by OR-Tools CP-SAT and are **not yet formally verified inside Lean's kernel**; this bound should therefore be treated as **computational, not formally verified** until full dual-certificate + recurrence + Abel-lemma formalization is completed.
  - **Repository:** https://github.com/tombudd/una-erdos-verification
  - **Interactive Google Colab Verifier:** https://colab.research.google.com/github/tombudd/una-erdos-verification/blob/master/notebooks/una1_erdos302_and_301_frontier_colab.ipynb

### 2. Open Erdős Problem #301 (`1/a = 1/b_1 + ... + 1/b_k` forbidden)
- **UNA-1 v3 (`UNA1-V3-ERDOS301-ARBK-PUSH-03`, `5m 50s` on single Mac Studio, `6,793` arbitrary-`k` cuts):**
  - Exact rational bound on `M = 1,441,440`: **`41,663 / 51,597 ≈ 0.807469`** (`PASS_SMOOTH_FIBER_LEAN4_VERIFIED`, 0 axioms).
- **Standalone Lean 4.32.2 Reference Prototype V11 (`erdos301_v11_record/erdos301_v11_profile_cert.lean`, `0.62s`, 0 axioms + `erdos301_v11_farkas_prefixes.lean`, `1.14s`, 93.89% weight kernel-verified):**
  - Exact rational bound: **`5,231,575 / 6,604,416 ≈ 0.792133`** (`< 4/5`, closing 49% of the remaining gap to `0.784298`).

---

## Provenance Transparency
- **UNA-1 v3 Runtime Campaigns:** Offline deterministic solving (`HiGHS`, `OR-Tools CP-SAT`, Python `fractions.Fraction`) and Lean 4.32.2 kernel verification executed on Tom Budd's local Apple Mac Studio without invoking neural language models inside the solver loop. External AI assistance (Google Antigravity) was used to help prototype, debug, and package the scripts, Stage-0 bootstrap toolchain components, and Lean certificate emitters.
- **Reference Prototypes (`erdos301_v11_record/`, `erdos302_reference_prototype/`):** Explicitly labeled externally assisted reference prototypes developed with Google Antigravity assistance (deterministic solvers + standalone Lean 4.32.2, zero Mathlib, zero `sorry`).

---

## Independent Verification (One Command)
```bash
lean erdos302_reference_prototype/erdos302_record_cert.lean
lean erdos301_v11_record/erdos301_v11_profile_cert.lean
python3 verify_receipts.py
```
