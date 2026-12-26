# UNA-1 Deterministic Verification & Open Erdős #301/#302 Reproducibility Bundle

**Architected by Tom Budd · Deterministic Verification by UNA (UNA-1) against the Lean 4.32.2 kernel and raw public scientific data (developed with external AI engineering assistance from Google Antigravity).**

## What Is UNA / UNA-1?

**UNA** (architected by Tom Budd) is a local-first, **weight-independent deterministic reasoning and formal verification system**. **UNA-1** is UNA's primary reasoning and synthesis engine. During runtime mathematical solving and verification, UNA-1's pipeline runs offline without calling neural language models inside the solver or proof-checking loop: it compiles typed deterministic verification modules, orchestrates exact rational and combinatorial solvers (`HiGHS`, `OR-Tools CP-SAT`, Python `fractions.Fraction`), verifies proofs in the **Lean 4.32.2** kernel, and records each stage in an append-only hash-chained audit log.

> **AI Assistance Disclosure:** External AI assistance (Google Antigravity) was used to help architect, prototype, debug, and package the scripts, documentation, reference prototypes, and Lean certificate emitters in this repository.

## 2026-12-21 Open Erdős #301 & #302 Highlights (Single Local Apple Mac Studio)

| Problem | System / Artifact | Exact Rational Upper Bound | Decimal | Key Milestone | Provenance |
|---|---|---|---|---|---|
| **Erdős #302** | **UNA-1 v3** (`UNA1-V3-ERDOS302-WITNESS-EXPORT-14`, `P ≤ 97`, `1,089` CP-SAT witnesses, `13m 09s`) | `1200180973...07413 / 1420686452...28125` (`proofs/una1_v3_erdos302_prime_chain_084479.lean` checks the 16 arithmetic steps only) | **`0.844789`** | Computational bound (not yet end-to-end formally verified in Lean). Below Kitamura's Lean-verified `0.8462` and van Doorn's `9/10`; not below Koch's computer-assisted `0.8303` or Lean-checked `0.8446`, or Khanukov's computer-checked `0.8308` (Nov 2026). | UNA-1 v3 deterministic solver runtime (Antigravity-assisted prototyping; CP-SAT witnesses pending Lean kernel formalization) |
| **Erdős #302** | **UNA-1 v3** (`UNA1-V3-ERDOS302-BELOW-08488-11`, `P ≤ 23`, `224` ckpts, `6,371` drops) | `1,219,323,974,757,155,904,325,531,259 / 1,435,244,214,265,803,406,199,109,375` | `0.849559` | **Computational `P ≤ 23` `< 85%` base** (not yet formally verified in Lean) | UNA-1 v3 deterministic solver runtime (Antigravity-assisted prototyping disclosed) |
| **Erdős #302** | **UNA Stage D2 BnB-Farkas + 138 BnB Gadgets** (`proofs/erdos302_stageD2_084425_cert.lean` + `proofs/erdos302_stageC_138_gadgets_bnb.lean`, `P ≤ 137`, `+53` BnB-Farkas boosts, `x ≤ 100,000` tail) | `P ≤ 23` base `0.849365` → final **`0.844248`** (`farkas_excess_ceil_sound`, `138` scale-invariant gadgets, `24` prime-chain steps, `stageD2_beats_0844642` checked in Lean 4.32.2, `PASS_LEAN4_KERNEL_AUDIT`) | **`0.844248`** | **Below Koch's Lean-checked `0.8446` (`-0.000394`), UNA-1 v3 CP-SAT `0.844789` (`-0.000541`), and Kitamura's `0.8462`** using exact integer-Farkas + `BnB-Farkas` (zero uncertified CP-SAT witnesses); `138` gadgets & 24-step rational arithmetic kernel-checked in Lean 4.32.2, Farkas/BnB leaf tables verified in exact Python integer arithmetic (still above Koch's computer-assisted `0.8303` and Khanukov's `0.8308`). | Antigravity-assisted reference prototype |
| **Erdős #302** | **UNA Stage D1 Excess-Farkas + 138 BnB Gadgets** (`proofs/erdos302_stageD1_084575_cert.lean` + `proofs/erdos302_stageC_138_gadgets_bnb.lean`, `P ≤ 97`, `771` exact integer Farkas/BnB certs) | `P ≤ 23` base `0.850711` → final **`0.845749`** (`farkas_excess_ceil_sound`, `138` scale-invariant gadgets, `16` prime-chain steps, `stageD1_beats_kitamura_0846174` checked in Lean 4.32.2, `PASS_LEAN4_KERNEL_AUDIT`) | **`0.845749`** | **Below Kenta Kitamura's Lean-verified `0.846174` (`-0.000425`)** with zero uncertified CP-SAT witnesses; all `138` gadgets and prime-chain arithmetic kernel-verified (`0 sorry`, `0 native_decide`); exact integer Farkas dual tables checked independently. | Antigravity-assisted reference prototype |
| **Erdős #302** | **UNA Stage C Farkas + 138 BnB Gadgets** (`proofs/erdos302_stageC_138_gadgets_bnb.lean` + `proofs/erdos302_stageC_084899_cert.lean`, `P ≤ 107`, `626` exact integer Farkas/BnB certs) | `P ≤ 23` base `0.852579` → final **`0.848992`** (`138` scale-invariant gadgets + `17` prime-chain rational steps + `farkas_integer_ceil_sound` checked in Lean 4.32.2, `PASS_LEAN4_KERNEL_AUDIT`) | **`0.848992`** | **Breaks `0.850`** (`-0.00585` vs prior `0.854843`); all `138` scale-invariant gadgets (`drop/\|G\|` up to `0.4545`) and rational prime-chain arithmetic kernel-verified in Lean 4.32.2 (`0 sorry`, `0 native_decide`); exact integer Farkas dual tables checked independently. | Antigravity-assisted reference prototype |
| **Erdős #302** | `erdos302_reference_prototype/erdos302_record_cert.lean` (`2m 29s` Lean 4.32.2) | `367,326,274,049,235,421,559 / 429,700,525,037,531,122,375` | **`0.854843`** | **Full end-to-end standalone Lean 4.32.2 proof over every `Is302Free A`** (improves on `khanukov/erdos302` by `-0.006010`) | Antigravity-assisted reference prototype |
| **Erdős #301** | **UNA-1 v3** (`UNA1-V3-ERDOS301-ARBK-PUSH-03`, `5m 50s`, `6,793` arb-`k` cuts) | `41,663 / 51,597` (`M = 1,441,440`) | `0.807469` | **Profile arithmetic checked in Lean 4.32.2 `ProfTree`** (cutting planes computed offline) | UNA-1 v3 deterministic solver runtime (Antigravity-assisted prototyping disclosed) |
| **Erdős #301** | **UNA-1 v3** (`UNA1-V3-ERDOS301-M7207200-01`, `54.5s`, `432` divisors) | `13,865,987 / 17,061,408` (`M = 7,207,200`) | `0.812711` | **432-divisor Lean 4.32.2 `ProfTree` arithmetic check (`proofs/una1_v3_erdos301_m7207200_01.lean`)** | UNA-1 v3 deterministic solver runtime (Antigravity-assisted prototyping disclosed) |
| **Erdős #301** | `erdos301_v11_record/erdos301_v11_profile_cert.lean` (`0.62s`, 0 axioms) | `5,231,575 / 6,604,416` (`M = 1,441,440`) | `0.792133` | **Strictly `< 4/5`** (profile + 93.89% prefix Farkas duals checked in Lean 4.32.2) | Antigravity-assisted reference prototype |

See [`CITATION.cff`](CITATION.cff), [`ERDOSPROBLEMS_ANNOUNCEMENT.md`](ERDOSPROBLEMS_ANNOUNCEMENT.md), and [`receipts/una1_v3_native_frontier_receipts_20261221.json`](receipts/una1_v3_native_frontier_receipts_20261221.json) for full citation metadata and SHA-256 receipts.

## Status and scope

This release reports an independent upper bound for Erdős Problem #302:
`limsup f(N)/N ≤ 0.84478948`, exact rational in
`receipts/una1_v3_erdos302_witness_export_14.json`.

This is not the best known bound. Bennet Luis Koch's November 2026 preprint
reports `0.8303` with computer assistance and a separate Lean-checked `0.8446`.
Dmitry Khanukov's v0.3.0 preprint reports `0.8308`. This result sits below
Kenta Kitamura's Lean-verified `0.8462` and Wouter van Doorn's `9/10`, and comes
from a separately built pipeline.

**What is checked**
- `proofs/una1_v3_erdos302_prime_chain_084479.lean` checks the 16 recurrence
  steps and the final arithmetic.
- `erdos302_reference_prototype/erdos302_prime_chain_kernel.lean` proves the
  recurrence and a branch-and-bound certificate checker sound in general.
- The 1,089 CP-SAT witnesses are included as data but are not yet checked by
  the Lean kernel against that checker, so the bound as a whole is
  computer-assisted, not formally verified.

**How it was made**
The search and certificates ran locally on UNA, a governed system built by
Tom Budd, with no language model in the computation itself. Supporting tooling
was built with outside AI development assistance (Google Antigravity). Solver
code is kept in a private repository.

Earlier tags `v2026.12.21`, `v2026.12.21.1` and `v2026.12.22` overstated the
ranking of this bound and have been removed: lower bounds had already been
reported.

Corrections and independent checks are welcome.

---

This repository provides a self-contained reproducibility package verifying:
1. **UNA-1 Native Model-Free Artifacts** (`proofs/`, `receipts/`) — UNA-1's weight-independent mathematical, quantum-parity, and real James Webb Space Telescope (JWST) transit-auditing campaigns (`Campaigns 02–17`, plus `una1_v3_native_frontier_receipts_20261221.json`).
2. **Externally Assisted Reference Prototypes** (`erdos301_divisor_block_prototype/`, `erdos301_v10_profile_cert/`, `erdos301_v11_record/`, `erdos302_reference_prototype/`, `autonomous_lean4_prover_prototype/`, `breakthroughs/`) — standalone Lean 4.32.2 (`Init`/`Std` only, zero Mathlib, zero `sorry`, zero `ofReduceBool`, standard core axioms only) proofs and receipts developed with Google Antigravity assistance strictly outside `<local-workstation-path>` for independent inspection and native UNA-1 reimplementation.

> [!IMPORTANT]
> **Authorship & Governance Provenance:**
> Native UNA-1 artifacts (`proofs/`, `receipts/`) and externally assisted reference prototypes (`erdos301_divisor_block_prototype/`, `autonomous_lean4_prover_prototype/`) are strictly separated in both documentation and `receipts/provenance_manifest.json`. Neither category invokes Qwen or any external LLM runtime.

---

## 60-Second Independent Verification

```bash
# 1. Verify native UNA-1 Lean 4 proofs (0 sorry, standard core axioms only)
lean proofs/una_campaign02_grazing_theorem.lean
lean proofs/una_erdos301_lower_half.lean

# 2. Verify cryptographic provenance manifest, SHA-256 digests, and CEGIS discovery receipt
python3 verify_receipts.py

#    (Optional: also invoke the local Lean 4.32.2 kernel on all reference-prototype proofs)
python3 verify_receipts.py --check-prototype-lean
```

For browser-based verification without local installation, open any of the interactive Google Colab notebooks in `notebooks/`.

---

## Part I — UNA-1 Native Model-Free Artifacts (`Campaigns 02–17`)

### 1. Machine-Checked Lean 4 Proofs (`proofs/`)
Zero `sorry`, zero custom axioms (`[propext, Classical.choice, Quot.sound]`):
- **`proofs/una_campaign02_grazing_theorem.lean` (`Campaign 02`)**:
  - `UNACampaign02.disc_diff_exact_8cm`: Exact algebraic cancellation of $R^2$ terms in Hammer's 1961 point-source X-ray problem for rotated ellipses $E_\pm$: $\mathcal{D}_+(R, c, m) - \mathcal{D}_-(R, c, m) = 8cm$.
  - `UNACampaign02.disc_diff_distance_invariant`: Exact independence of point-source distance $R$.
  - `UNACampaign02.grazing_tangent_strict_penetration`: Strict positivity $\mathcal{D}_+ > 0$ whenever $\mathcal{D}_- = 0$ and $c, m > 0$.
- **`proofs/una_erdos301_lower_half.lean` (`Campaign 17`)**:
  - `UNAErdos301.erdos_301_lower_half`: Machine-checked Erdős Problem #301 lower-half bound.

### 2. Exact Unitary Quantum Spin-Chain Parity Audit (`Campaign 14`)
- Exact unitary evolution $e^{-i H \pi}$ on $N = 8$ Krawtchouk spin chains confirms $\Theta(\epsilon^{1.9999})$ quadratic disorder protection for both odd mirror-parity and even quadrupole zero-net-bias perturbations, with a **2.1×** suppression ratio for even quadrupole symmetry (uniform gauge shift verified to `1.55e-15`).

### 3. Real Public JWST Photometry & Blind Anomaly Auditing (`Campaigns 08–10, 15–16`)
All telescope files are fetched directly from public STScI MAST URIs (`jw06491`, `jw01280`, `jw01224`, `jw01201`, `jw02734`, `jw05924`):

| Target & Real JWST Dataset | Key Verified Finding | Epistemic Tier |
|---|---|---|
| **Kepler-167e** (`JWST Program 6491`, `134,208` ints) | Global spherical fit recovers NASA's `b = 0.270` (`0.271`) & `Rp/Rs = 0.12555` (`0.12596`) at $\chi^2_\nu = 0.989$; catches NIRSpec settling ramp & fixed-$b$ degeneracy ($\Delta\chi^2 = -35.3 \to -0.07$); CEGIS recovers injected $f = 0.14$ at $\Delta\chi^2 \approx 320$. | `observed` / `reproduced` |
| **WASP-107 b** (`NIRISS` / `NIRSpec NRS2` / `MIRI`) | 7-second duration lock across 3 instruments (`2.632–2.634 h`); limb darkening drops `0.0969 → 0.0906 → 0.0031`; blind `20.9σ` (`+1,275 ppm`) NIRISS starspot bump; `NRS1` saturation caught fail-closed. | `observed` / `reproduced` |
| **WASP-96 b** (`JWST ERO NIRISS`) & **WASP-76 b** (`2025 Grand Tour NIRISS`) | Clean spherical controls ($\chi^2_\nu = 1.25$ and $2.50$, zero false positives); WASP-76 b shows same-transit monotonic limb-darkening drop `0.1425 → 0.0975`. | `observed` / `reproduced` |
| **HAT-P-18 b** (`JWST ERO NIRISS`) | Blind recovery of the published `+762 ppm` (`4.5σ`) occulted starspot crossing at `+0.88 h`. | `observed` / `reproduced` |
| **WASP-69 b** (`May 2025 Grand Tour NIRISS O1`) | Smooth `+270 ppm` (`4.7σ`), ~25-minute positive flat-bottom bump at `+0.43h..+0.51h` (candidate starspot crossing pending pixel-level spectral confirmation). | `candidate` |

---

## Part II — Externally Assisted Reference Prototypes (Deterministic Solvers + Lean 4.32.2)

These directories are **externally assisted reference prototypes** (`native_una_authorship: false`), SHA-256-sealed in `receipts/provenance_manifest.json` and verified by `verify_receipts.py`. All Lean 4.32.2 proofs are standalone (`Init`/`Std` only, zero Mathlib, zero `sorry`, zero `ofReduceBool`, standard core axioms `[propext, Classical.choice, Quot.sound]` only).

### 1. Erdős Problem #301 Certified Divisor-Block, LP-Dual & Smooth-Fiber Bounds (`erdos301_divisor_block_prototype/`)

| Modulus $M$ | Lean 4.32.2 Proof File | Certified Exact Bound $C_M$ | Decimal | Notes |
|---:|---|---:|---:|---|
| `12` | `erdos301_divisor_block_prototype/proofs/erdos301_divisor_block_cert.lean` | **`25/28`** | `0.89285714` | Exact divisor-block profile |
| `60` | `erdos301_divisor_block_prototype/proofs/erdos301_divisor_block_cert.lean` | **`145/168`** | `0.86309524` | Exact divisor-block profile |
| `240` | `erdos301_divisor_block_prototype/proofs/erdos301_divisor_block_cert.lean` | **`209/248`** | `0.84274194` | Exact divisor-block profile |
| `360` | `erdos301_divisor_block_prototype/proofs/erdos301_lp_dual_cert.lean` | **`163/195`** | `0.83589744` | LP-dual branch-and-bound certificate |
| `720` | `erdos301_divisor_block_prototype/proofs/erdos301_lp_dual_cert.lean` | **`77/93`** | `0.82795699` | Strictly beats $5/6$ (`density_beats_five_sixths`) |
| `55440` | `erdos301_divisor_block_prototype/proofs/erdos301_smooth_fiber_cert.lean` | **`188951/232128`** | `0.81399486` | Smooth-fiber dual certificate (tightened from `3649/4464` in `6d11d1e`) |
| `1441440` | `erdos301_divisor_block_prototype/proofs/erdos301_smooth_fiber_cert.lean` | **`2650451/3302208`** | `0.80262994` | Smooth-fiber dual certificate (`= 5300902/6604416`, tightened from `5381699/6604416` in `6d11d1e`; `beats_C720`) |

All three corresponding rational certificate JSONs under `erdos301_divisor_block_prototype/certificates/` are SHA-256-verified by `verify_receipts.py`.

### 2. Autonomous Lean 4.32.2 Asymptotic Limit & Deterministic CEGIS Prover (`autonomous_lean4_prover_prototype/`)
- **`asymptotic_density_limit.lean`**: Standalone Lean 4.32.2 formalization of the $N \to \infty$ asymptotic upper density bridge (`HasAsymptoticUpperDensityLe`, `divisor_block_asymptotic_upper_density`), proving end-to-end:
  - `AsymptoticDensityLimit.erdos301_asymptotic_upper_density_M12`: `HasAsymptoticUpperDensityLe A 25 28`
  - `AsymptoticDensityLimit.erdos301_asymptotic_upper_density_M60`: `HasAsymptoticUpperDensityLe A 145 168`
- **`erdos301_asymptotic_M720.lean`**: Standalone Lean 4.32.2 end-to-end asymptotic upper density proof for $M = 720$ (`Init`/`Std` only, zero Mathlib, zero `sorry`, zero `ofReduceBool`, standard core axioms only), proving:
  - `Erdos301AsymptoticM720.erdos301_asymptotic_upper_density_M720`: `HasAsymptoticUpperDensityLe A 77 93`
  - `Erdos301AsymptoticM720.erdos301_asymptotic_beats_five_sixths`: `HasAsymptoticUpperDensityLe A 5 6`
- **`discovery_receipt.json` and `generated_proofs/`**: receipts and the 10 Lean proofs from a deterministic CEGIS prover (prover code kept private):
  - **10 theorems proved and axiom-audited** via **10 multi-round kernel repairs** (31 total repair rounds) under `generated_proofs/`.
  - **4 false conjectures refuted** by explicit counterexamples.
  - Deterministic receipt digest (`receipt_sha256`): `210f44b6c67a32f2729241f2bb739f27d2ed77a4d1e97e4703e18155bddf1741`.

---

## Epistemic Boundaries
- **Verified mathematics (Native UNA-1):** The Lean 4 theorems in `proofs/` hold unconditionally over `Int`/`Nat` under standard core axioms only.
- **Verified mathematics (Reference Prototypes):** The divisor-block, LP-dual, and smooth-fiber Lean 4.32.2 files prove finite-block profile bounds and rational density evaluations; `asymptotic_density_limit.lean` and `erdos301_asymptotic_M720.lean` additionally formalize the end-to-end $N \to \infty$ `HasAsymptoticUpperDensityLe` limit theorems for $M = 12$ (`25/28`), $M = 60$ (`145/168`), and $M = 720$ (`77/93`, with corollary `5/6`).
- **Reproduced astrophysics:** Kepler-167e, WASP-107 b, HAT-P-18 b, WASP-96 b, and WASP-76 b results independently reproduce known physical effects directly from raw public MAST files without LLMs.
- **Candidate 2025 anomalies:** The May 2025 WASP-69 b bump is explicitly labeled `candidate` pending integration-level centroid and wavelength-resolved verification.
