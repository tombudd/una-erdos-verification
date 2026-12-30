/-!
  UNA AMDR-001 — Erdos #302 (General k-Scaled Cross-Fiber Egyptian Obstruction Family)
  and Erdos #123 (Brown's Complete-Sequence Coverage Step & Prime-Power Divisibility Closure).
  Authorship Provenance: EXTERNALLY_ASSISTED_CANDIDATE_WITH_UNA1_VERIFICATION.
  Mathlib-free Lean 4.32.2, standard core axioms only.
-/

namespace UNAAMDR001Erdos302And123

/-- Erdos #302: Universal cross-fiber Egyptian triple identity
    1/(a*(a+b)) + 1/(b*(a+b)) = 1/(a*b), cleared of denominators. -/
theorem erdos302_egyptian_triple_identity (a b : Nat) :
    (a * b) * (a * (a + b) + b * (a + b)) = (a * (a + b)) * (b * (a + b)) := by
  have h1 : a * (a + b) + b * (a + b) = (a + b) * (a + b) := by
    rw [Nat.add_mul]
  rw [h1]
  have h2 : (a * (a + b)) * (b * (a + b)) = (a * b) * ((a + b) * (a + b)) := by
    simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  exact h2.symm
#print axioms erdos302_egyptian_triple_identity

/-- Erdos #302: Infinite 3-parameter k-scaled Egyptian obstruction family
    1/(k*a*(a+b)) + 1/(k*b*(a+b)) = 1/(k*a*b) for all k, a, b. -/
theorem erdos302_k_scaled_egyptian_family (k a b : Nat) :
    (k * a * b) * (k * a * (a + b) + k * b * (a + b)) =
      (k * a * (a + b)) * (k * b * (a + b)) := by
  have h1 : k * a * (a + b) + k * b * (a + b) = k * ((a + b) * (a + b)) := by
    calc
      k * a * (a + b) + k * b * (a + b)
          = k * (a * (a + b)) + k * (b * (a + b)) := by simp [Nat.mul_assoc]
      _   = k * (a * (a + b) + b * (a + b)) := by rw [← Nat.mul_add]
      _   = k * ((a + b) * (a + b)) := by rw [← Nat.add_mul]
  rw [h1]
  simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
#print axioms erdos302_k_scaled_egyptian_family

/-- Erdos #123: Multiplicative closure of prime-power divisibility (smooth-number closure). -/
theorem erdos123_prime_power_divisibility_closure (p m n x y : Nat)
    (hx : x ∣ p ^ m) (hy : y ∣ p ^ n) :
    (x * y) ∣ p ^ (m + n) := by
  rcases hx with ⟨kx, hkx⟩
  rcases hy with ⟨ky, hky⟩
  refine ⟨kx * ky, ?_⟩
  rw [Nat.pow_add, hkx, hky]
  simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
#print axioms erdos123_prime_power_divisibility_closure

/-- Erdos #123: Brown's Criterion inductive coverage step for complete sequences.
    If every integer in [0, S] is representable and the next generator M satisfies M <= S + 1,
    then every integer t in [0, S + M] is either already in [0, S] or equals M + (t - M)
    with t - M in [0, S]. -/
theorem erdos123_brown_complete_sequence_step (S M t : Nat)
    (hM : M ≤ S + 1) (ht : t ≤ S + M) :
    t ≤ S ∨ (M ≤ t ∧ t - M ≤ S) := by
  omega
#print axioms erdos123_brown_complete_sequence_step

end UNAAMDR001Erdos302And123
