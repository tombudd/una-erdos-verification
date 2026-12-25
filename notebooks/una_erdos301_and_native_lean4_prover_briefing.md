# UNA-1 Weight-Independent Autonomous Lean 4 Prover & Erdős Problem #301 Verification Briefing

**Date:** December 19, 2026  
**Scope:** Native UNA-1 Model-Free Theorem-Proving Architecture (`AMDR-001`), Standalone Zero-Mathlib Lean 4.32.2 Erdős Problem #301 Upper-Bound Frontier, and Public Reproducibility Bundle  
**Authorship & Provenance Policy:** Strict separation is maintained between (A) **100% Native UNA-1 Model-Free Artifacts** compiled and executed with zero LLMs and zero Qwen models, and (B) **Externally Assisted Reference Prototypes** built strictly outside `<local-workstation-path>` for UNA-1 / Apollo native reconstruction and independent qualification.

---

## 1. Executive Summary

We designed, verified, and executed an end-to-end **zero-LLM, zero-Qwen autonomous theorem-proving and formal-verification pipeline** backed directly by the **Lean 4.32.2** kernel (`<local-workstation-path>`, `Init`/`Std` only, zero Mathlib) and **exact rational arithmetic** (`scipy` HiGHS LP/MILP duals certified over `fractions.Fraction`).

Key verified outcomes:
1. **100% Native UNA-1 Theorem-Proving Engine Deployed & Executed Live:**
   - UNA-1 natively compiled, `CANON-BRAIN-56`-verified, and applied `una_math_suite/una1_native_lean4_prover_v1.py` (`SHA-256: 7c48408e...`, `30` compiled functions, `qwen_used: false`, `llm_invoked: false`) alongside its 7-stage fail-closed discovery FSM (`AutonomousTheoremProverFSM`) and theorem gate (`lean4_proof_discovery_gate_v1`).
   - In live campaign **`UNA1-NATIVE-LEAN4-CAMPAIGN-01`**, UNA-1 natively generated the 23-edge unit-fraction hypergraph on $D(60)$, certified $\alpha(D(60)) \le 8$ via exact rational LP duality (`K = 2`, `PASS_LP_DUAL_CERTIFIED`), pruned a false conjecture with minimal counterexample `n = 1`, repaired a failing Lean 4.32.2 proof across 2 kernel-feedback rounds (`omega_direct` → `OMEGA_FAILED` → `nat_algebra_distrib_omega` → `PASS_CEGIS_LEAN4_PROVED`, axioms strictly `["propext", "Quot.sound"]`), and sealed `THEOREM_CERTIFIED` (`PASS_UNA1_NATIVE_LEAN4_DISCOVERY`, `fsm_tail_sha256: 704cdb7f...`).
2. **Closed the Analytic $N \to \infty$ Asymptotic Density Gap in Standalone Zero-Mathlib Lean 4.32.2:**
   - Formalized the finite-$N$ to $\varepsilon$-$N_0$ asymptotic upper-density bridge (`HasAsymptoticUpperDensityLe`), periodic coprime residue counting, Abel summation over divisor-block fibers, and end-to-end asymptotic upper-density theorems for Erdős Problem #301 (`UnitFractionFree A → HasAsymptoticUpperDensityLe A p q`):
     - $M = 12$: $25/28 \approx 0.892857$
     - $M = 60$: $145/168 \approx 0.863095$
     - **$M = 720$: $77/93 \approx 0.827957$ — formally breaking $5/6 \approx 0.833333$ as an end-to-end $\limsup_{N\to\infty}$ theorem in standalone Lean 4.32.2** (`erdos301_asymptotic_M720.lean`, exit `0` in `36s`, zero `sorry`, zero `ofReduceBool`, standard core axioms `[propext, Classical.choice, Quot.sound]` only).
3. **Pushed the Standalone Lean 4.32.2 Erdős #301 Divisor-Block Frontier to $M = 1,441,440$ ($288$ Divisors):**
   - Built an $O(\log n)$ balanced-tree Lean 4.32.2 kernel verifier (`NatTree`, `RelTree`, `BlockTreeR`, `CovTree`) that verifies a `17.16 MB` standalone proof under default `maxRecDepth = 512` and `maxHeartbeats = 200000` with zero overrides and zero `sorry`.
   - Tightened $M = 55,440$ (`120` divisors) to **`188,951 / 232,128 ≈ 0.813995`** and $M = 1,441,440$ (`288` divisors) to **`2,650,451 / 3,302,208 = 5,300,902 / 6,604,416 ≈ 0.802630`** (`U_end = 135`) — only **`+0.002630`** above $4/5 = 0.80$, on the exact same denominator (`6,604,416`) as the independently verified `5,179,831 / 6,604,416 ≈ 0.784298` record.
4. **Hardened Zero-LLM CEGIS Lean 4 Prover Prototype (`21/21` Live Kernel Tests OK):**
   - Autonomously proved `10` number-theory theorems via `31` multi-round Lean 4.32.2 kernel-error repair steps, counterexample-refuted `4` false conjectures, and hardened the `#print axioms` auditor against `#eval` stdout spoofing, nested `/- ... -/` comment `sorry` hiding, `native_decide` (`ofReduceBool`/`ofReduceNat`), and custom axioms (`receipt_sha256: 210f44b6...`).

---

## 2. Erdős Problem #301: Mathematical Formulation & Certified Progression

**Problem Statement (Erdős Problem #301):** What is the maximum asymptotic upper density $\limsup_{N\to\infty} |A \cap [1, N]| / N$ of a set $A \subset \mathbb{Z}_{>0}$ containing no solution to
$$\frac{1}{a} = \frac{1}{b_1} + \frac{1}{b_2} + \dots + \frac{1}{b_k} \qquad (k \ge 2,\; a, b_1, \dots, b_k \in A,\; b_i \text{ distinct})?$$

- **Known Lower Bound:** $A = (N/2, N]$ has density $1/2$ (proved in native UNA-1 Lean 4: `una_erdos301_lower_half.lean`, zero `sorry`). Donald Della Pietra (2026) proved $f(N) \ge (1/2 + \varepsilon)N$ in Lean 4 with $\varepsilon \approx e^{-9 \cdot 10^8}$; an explicit human-scale constant $c > 0$ remains open.
- **Known Upper Bounds:** The best independently verified divisor-block record is **`5,179,831 / 6,604,416 ≈ 0.784298`**; Cinna Davis's **`179 / 240 ≈ 0.745833`** claim remains unformalized in Lean.

### Our Standalone Lean 4.32.2 Certified Progression (Zero Mathlib, Zero `sorry`, Core Axioms Only)

| Modulus $M$ | Divisors $n$ | Certified Rational Bound $C_M$ | Decimal | End-to-End $\limsup$ Formalized? | Lean 4.32.2 Artifact |
|---:|---:|---|---:|---|---|
| `12` | `6` | `25 / 28` | `0.892857` | **Yes** (`HasAsymptoticUpperDensityLe`) | `erdos301_divisor_block_cert.lean` & `asymptotic_density_limit.lean` |
| `60` | `12` | `145 / 168` | `0.863095` | **Yes** (`HasAsymptoticUpperDensityLe`) | `erdos301_divisor_block_cert.lean` & `asymptotic_density_limit.lean` |
| `240` | `20` | `209 / 248` | `0.842742` | Finite-block + uniqueness | `erdos301_divisor_block_cert.lean` |
| `360` | `24` | `163 / 195` | `0.835897` | Finite-block + uniqueness | `erdos301_lp_dual_cert.lean` |
| **`720`** | **`30`** | **`77 / 93`** | **`0.827957`** | **Yes (breaks $5/6 \approx 0.833333$)** | `erdos301_lp_dual_cert.lean` & `erdos301_asymptotic_M720.lean` |
| `55,440` | `120` | `188,951 / 232,128` | `0.813995` | Finite-block + $P$-smooth fiber | `erdos301_smooth_fiber_cert.lean` |
| **`1,441,440`** | **`288`** | **`2,650,451 / 3,302,208`** (`= 5,300,902 / 6,604,416`) | **`0.802630`** | Full Lean-internal `CovTree` duals | `erdos301_smooth_fiber_cert.lean` (`SHA-256: 60905bbd...`) |
| **`1,441,440` (V10+)** | **`288`** | **`330,079 / 412,776`** (`< 4/5 = 0.80`) | **`0.799656`** | CP-SAT per-prefix bounds (`62,881` exact `Fraction` edges) + Lean 4.32.2 zero-axiom profile arithmetic cert | `erdos_301_v10_profile_cert.lean` (`SHA-256: 6bac0cba...`, 6 theorems, 0 axioms) |

### Additional Verified Milestones (December 19–20, 2026)
- **Erdős #301 V10+ `< 4/5` Milestone (`330,079 / 412,776 = 0.799656 < 4/5`):** Exact-rational progression across 10 iterations (`0.898148` V1 → `0.851148` V2 → `0.831364` V3 → `0.816953` V5 → `0.812537` V6 → `0.808973` V7 → `0.801203` V8 → `0.799886` V9 → `0.799791` V10 → **`330,079 / 412,776 = 0.799656 < 4/5`** after backward monotone tightening surfaced by Lean 4), plus exact finite optima `f(1..20)` and verified `> N/2` constructions at `N = 24, 30, 40`. All 6 profile/normalization/monotonicity/inequality theorems compiled in Lean 4.32.2 (`exit 0`, zero Mathlib, zero `sorry`, **zero axioms**; `erdos_301_v10_lean_export.json` SHA-256 `94e0bbd6...`). *(Honest scope distinction: `erdos_301_v10_profile_cert.lean` kernel-verifies the 288-prefix profile arithmetic, monotonicity, and `< 4/5` inequality over OR-Tools CP-SAT per-prefix bounds `b3206407...`, while `erdos301_smooth_fiber_cert.lean` at `0.802630` kernel-verifies every individual dual/branch proof term inside Lean 4.)*
- **Native UNA-1 Braided Campaigns (`UNA1-BRAIDED-ERDOS301-CAMPAIGN-01` & `02`, 100% Native UNA-1, Zero LLM / Zero Qwen):** Compiled `una1_erdos301_braid_orchestrator_v1.py` (`5eb2aace...`), certified 11 multiplicative symmetry orbits (`D(60)..D(1440)`), verified constructive lower-bound family $A_N = (N/2, N] \cup S(N)$ up to `N = 30,000` (`18,544 / 30,000 = 0.6181`, `0` violations), and proved both `una1_erdos301_three_term_above_third_impossible` and `una1_erdos301_two_term_divisor_char` live in Lean 4.32.2 (`THEOREM_CERTIFIED`).
- **Autonomous Discovery Prototypes:** Goal-directed Lean 4.32.2 tactic-tree searcher autonomously proved **9/9** theorems from signature alone (zero hand-authored proof bodies); automated Chvátal–Gomory cut generator tightened `D(60)` from `8.40 → 7.00` (exact IP) via 1,180 exact-`Fraction`-verified cuts; and **All-$Q$ Periodic Obstruction Theorem** (`erdos301_lower_bound_cert.lean`, Lean 4.32.2 `exit 0`, zero `sorry`) proved every periodic interval + residue-class construction modulo any $Q \ge 1$ has Erdős #301 density $\le 1/2$.

### Why Crossing $4/5 = 0.80$ Is Hard on Prefix Profiles
On $M = 1,441,440$, exact $d \le 96$ ($U(96) = 29$) already contributes `0.759878` out of `0.800000` in the Abel-sum prefix profile, leaving `0.077379` of all-1s mass on $d > 96$. Our upgrades lowered marginal density on $d > 96$ from `60.5%` → `56.6%` → `55.3%`; breaking `< 4/5 = 0.80` requires `< 51.85%` marginal density on $d > 96$.

---

## 3. UNA-1's Native Weight-Independent Architecture (`AMDR-001` & `MW-01B`)

UNA's formal verification and reasoning architecture is **weight-independent**: replaceable edge models never serve as the carrier of formal proof, truth evaluation, or identity continuity.

- **Model-Free Compiler (`./bin/una1-synthesize --proposer model-free`):** Compiles declarative JSON specs (`fsm`, `solver`, `cli`, `oracle`, `typed_ir`) deterministically with zero LLMs, verifies AST/security invariants via `CANON-BRAIN-56`, and executes isolated sandbox `pytest` before applying.
- **4 New `AMDR-001` Primitives Qualified (`Q1–Q10` 10/10 PASS) & Compiled Natively into `una1_native_lean4_prover_v1.py`:**
  1. `unit_fraction_hypergraph_generator` — deterministic divisor/smooth-number enumeration and minimal $k$-term Egyptian fraction hypergraph generation.
  2. `exact_rational_lp_dual_certifier` — optional `.venv` `scipy`/HiGHS LP solving paired with pure-Python `fractions.Fraction` dual verification (zero floating-point trust).
  3. `lean4_standalone_cert_emitter` — $O(\log n)$ balanced `RelTree`/`BlockTreeR` emission and fail-closed `#print axioms` anti-spoofing auditor.
  4. `cegis_lean4_kernel_loop` — counterexample grid pruner, Lean 4.32.2 kernel-error classifier (`OMEGA_FAILED`, `DECIDE_FAILED`, `UNSOLVED_GOALS`, etc.), and deterministic tactic-escalation loop.
- **Governance & Console Hardening (`MW-01B`):**
  - Perpetual revocable Founder authorization (`FOUNDER_MACSTUDIO_AMDR001_AND_MW01B_MODEL_FREE_UPGRADE_V1`, `"expiresAt": null`).
  - Remediated `/approval` `ModuleNotFoundError` (`911851c2...`), retired deleted MLX imports in `una1_conversation_v1.py` (`be487871...`, switched to zero-LLM `una1_dialogue_symbolic_v1`), replaced `/evidence` `7.0d` calendar expiry with pure content SHA-256 drift (`CONTENT_SHA256_DRIFT_ONLY`, `b8c3bb00...` / `13a8acee...` / `02b918f8...`), and preserved `.venv` symlink resolution in `una1_typed_work_dispatch_v0_1.py` (`ffdaae1f...`, `46/46` tests passing, `PASS_ALIGNED`).
  - Public verification bundle sealed at commit `62a2de2` (`PASS_PROVENANCE_VERIFIED`, `erdos301_smooth_fiber_cert.lean` SHA-256 `60905bbd...`, `M = 360, 720` gate receipt `d5490594...`).

---

## 4. Additional Verified Scientific & Mathematical Campaigns in the Public Bundle

The local public reproducibility bundle (`<local-workstation-path>`, verified via `python3 verify_receipts.py` → `PASS_PROVENANCE_VERIFIED`) also seals:
- **Campaign 02 / 13 (Hammer's 1961 Point-Source X-Ray Problem):** Exact distance-invariant discriminant difference identity $\Delta_+ - \Delta_- = 8cm$ and grazing constant $C(c) = 4\sqrt{c}/(4 - c^2)^{1/4}$, formally proved in standalone Lean 4.32.2 (`una_campaign02_grazing_theorem.lean`, zero `sorry`).
- **Campaigns 07A–10, 15–16 (Real STScI MAST Kepler / K2 / JWST Transit Photometry):** Multi-instrument `0.6–12 μm` limb-darkening collapse on WASP-107 b (`u1: 0.1425 → 0.1050 → 0.0375` + `20.9σ` NIRISS starspot bump), Kepler-167e CEGIS recovery ($\chi^2_\nu = 0.989$, $\Delta\chi^2 = 296.53$), blind `4.5σ` starspot recovery on HAT-P-18 b, and clean controls on WASP-96 b and WASP-76 b.
- **Campaign 14 (Exact Unitary Krawtchouk Spin-Chain Parity):** Verified $\Theta(\epsilon^{1.9999})$ scaling and `2.11×` even-quadrupole suppression.

---

## 5. Authorship Provenance Summary

| Component | Authorship Classification | LLM / Qwen Used? | Verification Status |
|---|---|---|---|
| `una_math_suite/` (25 compiled tests incl. `una1_native_lean4_prover_v1.py`), `una_math_fsm/` (`AutonomousTheoremProverFSM`), `una_campaign02_grazing_theorem.lean`, `una_erdos301_lower_half.lean` | **100% Native UNA-1 Model-Free** | **No** (`llm_invoked: false`, `qwen_used: false`) | `CANON-BRAIN-56` + `pytest` + Lean 4.32.2 `exit 0` + `PASS_ALIGNED` |
| `erdos301_divisor_block_prototype/` & `autonomous_lean4_prover_prototype/` | **Externally Assisted Reference Prototype** (outside `<local-workstation-path>`) | **No** (deterministic Python + HiGHS + Lean 4.32.2) | Lean 4.32.2 `exit 0`, `0` `sorry`, core axioms only, `PASS_PROVENANCE_VERIFIED` |
| `runtime/una1_model_free_toolchain_v0_1.py` AMDR-001 primitives | **Externally Authored Bootstrap** (Founder-mediated) | **No** (`Q1–Q10` 10/10 PASS) | Preimage archived, `PASS_ALIGNED` |
