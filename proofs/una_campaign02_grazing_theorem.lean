/-
  UNA-1 Campaign 13 — Machine-Checked Lean 4 Proof of Campaign 02 Exact Grazing-Tangency Theorem
  Zero sorry, zero custom axioms, pure core Lean 4 kernel verification.
-/

namespace UNACampaign02

def A_plus (c m : Int) : Int := 1 + m * m + c * m
def A_minus (c m : Int) : Int := 1 + m * m - c * m
def B_plus (R c m : Int) : Int := R * (2 * m * m + c * m)
def B_minus (R c m : Int) : Int := R * (2 * m * m - c * m)
def C_coeff (R m : Int) : Int := m * m * R * R - 1

def disc_plus (R c m : Int) : Int :=
  (B_plus R c m) * (B_plus R c m) - 4 * (A_plus c m) * (C_coeff R m)

def disc_minus (R c m : Int) : Int :=
  (B_minus R c m) * (B_minus R c m) - 4 * (A_minus c m) * (C_coeff R m)

/-- Theorem 1: Exact Hammer Point-Source Discriminant Difference Identity:
    D_+(R, c, m) - D_-(R, c, m) = 8 * c * m for all R, c, m (exact cancellation of R^2 terms). -/
theorem disc_diff_exact_8cm (R c m : Int) :
    disc_plus R c m - disc_minus R c m = 8 * c * m := by
  unfold disc_plus disc_minus A_plus A_minus B_plus B_minus C_coeff
  grind

/-- Theorem 2: Distance Invariance — the discriminant gap is independent of point-source distance R. -/
theorem disc_diff_distance_invariant (R1 R2 c m : Int) :
    disc_plus R1 c m - disc_minus R1 c m = disc_plus R2 c m - disc_minus R2 c m := by
  rw [disc_diff_exact_8cm R1 c m, disc_diff_exact_8cm R2 c m]

/-- Theorem 3: Strict Grazing-Tangency Penetration —
    Whenever the ray is tangent to E_- (D_- = 0) with c > 0 and m > 0, D_+ = 8*c*m > 0 strictly. -/
theorem grazing_tangent_strict_penetration (R c m : Int)
    (htan : disc_minus R c m = 0) (hc : 0 < c) (hm : 0 < m) :
    0 < disc_plus R c m := by
  have hdiff := disc_diff_exact_8cm R c m
  rw [htan] at hdiff
  have hcm : 0 < c * m := Int.mul_pos hc hm
  have h8 : 0 < 8 * (c * m) := Int.mul_pos (by decide) hcm
  grind

end UNACampaign02

#print axioms UNACampaign02.disc_diff_exact_8cm
#print axioms UNACampaign02.disc_diff_distance_invariant
#print axioms UNACampaign02.grazing_tangent_strict_penetration
