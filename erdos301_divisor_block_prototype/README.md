# Erdős Problem #301 — Divisor-Block Reference Prototype

> [!IMPORTANT]
> **Authorship & Governance Provenance (Founder Rule 2026-12-16):**
> This directory is an **externally assisted reference prototype** created strictly outside `<local-workstation-path>` for UNA-1 / Apollo to independently inspect, validate, and natively reimplement. It is **not** native UNA authorship and must not be claimed as such.

**Zero LLMs. Zero external Python packages. Zero Mathlib. Zero `sorry`. Zero custom axioms.**

---

## Mathematical Overview

Erdős Problem #301 asks for the maximum cardinality $f(N)$ of a subset $A \subseteq \{1, \dots, N\}$ containing no distinct $a, b_1, \dots, b_k \in A$ ($k \ge 2$) such that
$$\frac{1}{a} = \sum_{i=1}^{k} \frac{1}{b_i}.$$

For any modulus $M = \prod_{j=1}^r p_j^{a_j}$ with divisors $1 = d_1 < d_2 < \dots < d_D = M$:
1. Partition $\{1, \dots, N\} = \bigsqcup_{m \in \mathcal{B}_M,\, m \le N} m \cdot P(\lfloor N/m \rfloor)$, where $P(t) = \{d \mid M : d \le t\}$ and $\mathcal{B}_M = \{m \ge 1 : v_{p_j}(m) \equiv 0 \pmod{a_j + 1}\}$.
2. The base set $\mathcal{B}_M$ has exact natural density
   $$c_M = \prod_{p^a \| M} \frac{p^a (p - 1)}{p^{a+1} - 1}.$$
3. By scale invariance of $1/a = \sum 1/b_i$, each block satisfies $|A \cap (m \cdot P(t))| \le \alpha(P(t)) \le U_M(t)$.
4. Summing over $m \in \mathcal{B}_M$ yields the exact rational asymptotic upper bound
   $$C_M = c_M \sum_{i=1}^{D} U_M(d_i) \left(\frac{1}{d_i} - \frac{1}{d_{i+1}}\right) \quad \left(\frac{1}{d_{D+1}} := 0\right).$$

## Verified Results ($M = 12, 60, 240$)

| Modulus $M$ | Divisors $D$ | Base Density $c_M$ | $\alpha(P(M))$ | Tight Witness $W_M$ | Exact Bound $C_M$ | Decimal | Proof Cert Nodes |
|---:|---:|---:|---:|---|---:|---:|---:|
| `12` | `6` | `3/7` | `4` | `[1, 2, 3, 4]` | **`25/28`** | `0.89285714` | `6` |
| `60` | `12` | `5/14` | `7` | `[1, 2, 3, 4, 5, 10, 60]` | **`145/168`** | `0.86309524` | `45` |
| `240` | `20` | `10/31` | `9` | `[1, 2, 3, 4, 5, 8, 10, 16, 60]` | **`209/248`** | `0.84274194` | `1,135` |

Strict monotone improvement verified in Lean 4:
$$\frac{209}{248} < \frac{145}{168} < \frac{25}{28} < 1.$$

## Independent Reproduction

```bash
# 1. Regenerate exact rational JSON certificate and standalone Lean 4.32.2 proof,
#    and verify directly with the Lean 4.32.2 kernel:
python3 erdos301_divisor_block.py --verify-lean <local-workstation-path>

# 2. Or compile the standalone Lean 4.32.2 proof directly:
<local-workstation-path> proofs/erdos301_divisor_block_cert.lean

# 3. Run the pure-stdlib unit & adversarial test suite:
python3 -m unittest discover -s . -p "test_*.py" -v
```

## Exact Epistemic Boundary (What Lean 4 Proves vs. What Python Tests)

- **Machine-checked in Lean 4.32.2 (`proofs/erdos301_divisor_block_cert.lean`, zero `sorry`, zero Mathlib, standard core axioms only `[propext, Classical.choice, Quot.sound]`):**
  - Exact `PosRat`, `sumUnits`, and `UnitFractionFree` definitions.
  - `unitFractionFree_pullback`: exact scale invariance under multiplication by any $m > 0$.
  - `divisor_block_decomp_M12`, `divisor_block_decomp_M60`, `divisor_block_decomp_M240` and `divisor_block_unique_M12`, `divisor_block_unique_M60`, `divisor_block_unique_M240`: existence, valuation congruence (`InBaseSet`, i.e., $v_p(m) \equiv 0 \pmod{a+1}$), and **uniqueness** (pairwise disjointness) of divisor-block factorization $n = m \cdot d$ with $d \mid M$ and $m \in \mathcal{B}_M$.
  - `divs12_complete`, `divs60_complete`, `divs240_complete`: exact completeness `d ∈ divsM ↔ 0 < d ∧ d ∣ M`.
  - `isValidRel_sound` and `checkCert_sound`: soundness of the relation checker and `ProofCert` (`contra`, `triv`, `pack`, `branch`) tree verifier.
  - `prefix_profile_bound_M12`, `prefix_profile_bound_M60`, `prefix_profile_bound_M240`: exact upper bounds $|S| \le \alpha(P(d))$ for every divisor $d \mid M$ and every `UnitFractionFree` duplicate-free $S \subseteq P(d)$.
  - `witness_M12_valid`, `witness_M60_valid`, `witness_M240_valid`: exact tight duplicate-free (`Nodup`) lower-bound witnesses proving $\alpha(P(M)) = 4, 7, 9$.
  - `cM12_eq`/`cM60_eq`/`cM240_eq`, `density_norm_M12`/`M60`/`M240`, `density_bound_M12`/`M60`/`M240`, and `density_strict_monotone`: exact `baseDensity` derivation from `primePowers`, normalization identity $c_M \sum_{d \mid M} 1/d = 1$, exact rational evaluations $C_{12} = 25/28$, $C_{60} = 145/168$, $C_{240} = 209/248$ (definitionally tied to `divsM` and `profileM`), and strict monotonicity.
- **Verified in Python tests (`test_erdos301_divisor_block.py`), not yet formalized in Lean:**
  - The analytic $N \to \infty$ summation-by-parts / Tauberian limit $f(N)/N \le C_M + o(1)$ from finite-$N$ block counts to the asymptotic constant $C_M$.
