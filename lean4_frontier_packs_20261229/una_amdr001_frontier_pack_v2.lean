/-!
  UNA AMDR-001 Frontier Pack v2 (Mathlib-Free Lean 4.32.2, standard core axioms only)
  - Erdos #302: Consecutive-denominator telescoping 3-term & 4-term Egyptian families
  - Erdos #699: Multi-prime simultaneous witness product lift for binomial gcds
  - 3D Integer Cauchy-Schwarz via 3D Lagrange identity
  Authorship Provenance: EXTERNALLY_ASSISTED_CANDIDATE_WITH_UNA1_VERIFICATION.
-/

namespace UNAAMDR001FrontierPackV2

/-- Erdos #302: Infinite 2-parameter k-scaled consecutive-denominator Egyptian triple family
    1/(2*k*a*(a+1)) + 1/(2*k*(a+1)*(a+2)) = 1/(k*a*(a+2)), cleared of denominators. -/
theorem erdos302_telescoping_triple_family (k a : Nat) :
    (k * a * (a + 2)) * (2 * k * (a + 1) * (a + 2) + 2 * k * a * (a + 1)) =
      (2 * k * a * (a + 1)) * (2 * k * (a + 1) * (a + 2)) := by
  grind
#print axioms erdos302_telescoping_triple_family

/-- Erdos #302: Infinite 4-term telescoping unit-fraction chain family
    1/(3*a*(a+1)) + 1/(3*(a+1)*(a+2)) + 1/(3*(a+2)*(a+3)) = 1/(a*(a+3)),
    cleared of the common denominator 3*a*(a+1)*(a+2)*(a+3). -/
theorem erdos302_four_term_telescoping_chain (a : Nat) :
    (a + 2) * (a + 3) + a * (a + 3) + a * (a + 1) = 3 * (a + 1) * (a + 2) := by
  grind
#print axioms erdos302_four_term_telescoping_chain

/-- Coprime product divisibility lemma (pure Init, zero Mathlib):
    if Nat.gcd p q = 1 and p | x and q | x, then (p * q) | x. -/
theorem coprime_mul_dvd_of_dvd_of_dvd (p q x : Nat)
    (hcop : Nat.gcd p q = 1) (hp : p ∣ x) (hq : q ∣ x) : (p * q) ∣ x := by
  rcases hp with ⟨k, rfl⟩
  have hq_k : q ∣ k := by
    have h1 : q ∣ k * p := by simpa [Nat.mul_comm] using hq
    have hcop' : Nat.gcd q p = 1 := by simpa [Nat.gcd_comm] using hcop
    exact (Nat.Coprime.dvd_of_dvd_mul_right hcop' h1)
  rcases hq_k with ⟨m, rfl⟩
  exact ⟨m, by simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]⟩
#print axioms coprime_mul_dvd_of_dvd_of_dvd

/-- Erdos #699 Multi-Prime Witness Lift:
    If coprime witnesses p, q each divide both A and B (e.g. two binomial coefficients),
    then p * q divides Nat.gcd A B. -/
theorem erdos699_multi_prime_gcd_lift (p q A B : Nat)
    (hcop : Nat.gcd p q = 1)
    (hpA : p ∣ A) (hpB : p ∣ B)
    (hqA : q ∣ A) (hqB : q ∣ B) :
    (p * q) ∣ Nat.gcd A B := by
  have hp_g : p ∣ Nat.gcd A B := Nat.dvd_gcd hpA hpB
  have hq_g : q ∣ Nat.gcd A B := Nat.dvd_gcd hqA hqB
  exact coprime_mul_dvd_of_dvd_of_dvd p q (Nat.gcd A B) hcop hp_g hq_g
#print axioms erdos699_multi_prime_gcd_lift

/-- Helper: Int square non-negativity. -/
theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  cases z with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n => exact Int.natCast_nonneg ((n + 1) * (n + 1))
#print axioms int_sq_nonneg

/-- 3D Lagrange Identity over Int. -/
theorem lagrange_identity_3d (a b c d e f : Int) :
    (a * a + b * b + c * c) * (d * d + e * e + f * f) =
      (a * d + b * e + c * f) * (a * d + b * e + c * f)
      + (a * e - b * d) * (a * e - b * d)
      + (a * f - c * d) * (a * f - c * d)
      + (b * f - c * e) * (b * f - c * e) := by
  grind
#print axioms lagrange_identity_3d

/-- 3D Integer Cauchy-Schwarz Inequality:
    (a*d + b*e + c*f)^2 <= (a^2 + b^2 + c^2)*(d^2 + e^2 + f^2). -/
theorem cauchy_schwarz_3d_int (a b c d e f : Int) :
    (a * d + b * e + c * f) * (a * d + b * e + c * f) ≤
      (a * a + b * b + c * c) * (d * d + e * e + f * f) := by
  have hlag := lagrange_identity_3d a b c d e f
  have h1 := int_sq_nonneg (a * e - b * d)
  have h2 := int_sq_nonneg (a * f - c * d)
  have h3 := int_sq_nonneg (b * f - c * e)
  omega
#print axioms cauchy_schwarz_3d_int

end UNAAMDR001FrontierPackV2
