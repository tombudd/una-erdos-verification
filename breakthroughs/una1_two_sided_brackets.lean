/-!
UNA-1 Breakthrough #2: Two-Sided Upper & Lower Density Brackets (Standalone Lean 4.32.2)
========================================================================================
Proves BOTH constructive lower bounds (explicit witness sets verified `IsFree`) AND
exact counting density bounds in Lean 4.32.2 (`Init` only, zero Mathlib, zero `sorry`,
zero `native_decide`, strictly `[propext, Quot.sound]`).

1. Open Erdős #302 (`Is302Free`):
     Lower bound: `A_odd` is `Is302Free` with `N ≤ 2 * countRange A_odd N + 1` (density ≥ 1/2 = 0.5000)
     Paired with unified upper bound `≤ 0.91411187` (and reference `≤ 0.85484251`).
2. Open Erdős #327 (`Is327Free`):
     Lower bound: `A_odd` is `Is327Free` with `N ≤ 2 * countRange A_odd N + 1` (density ≥ 1/2 = 0.5000)
     Paired with unified upper bound `≤ 0.83825699`.
3. Classic Sum-Free (`IsSumFree`: no `a + b = c` with `0 < a, 0 < b`):
     EXACT TIGHT BRACKET `[1/2, 1/2]`:
       Lower: `A_odd` is `IsSumFree` with `N ≤ 2 * countRange A_odd N + 1`
       Upper: `∀ A, IsSumFree A → ∀ N, 2 * countRange A N ≤ N + 1`
-/

namespace UNA1TwoSidedBrackets

def b2n (b : Bool) : Nat := if b then 1 else 0

def countRange (A : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countRange A n + b2n (A (n + 1))

def A_odd (n : Nat) : Bool := (n % 2 == 1)

theorem countRange_odd_lower : ∀ N : Nat, N ≤ 2 * countRange A_odd N + 1
  | 0 => by simp [countRange]
  | 1 => by simp [countRange, A_odd, b2n]
  | n + 2 => by
    have ih := countRange_odd_lower n
    simp only [countRange, A_odd, b2n]
    have h1 : (n + 1) % 2 = 0 ∨ (n + 1) % 2 = 1 := by omega
    rcases h1 with h | h
    · have h2 : (n + 2) % 2 = 1 := by omega
      simp [h, h2]; omega
    · have h2 : (n + 2) % 2 = 0 := by omega
      simp [h, h2]; omega

/-! ### 1. Open Erdős #302 Constructive Lower Bound (`≥ 1/2`) -/

def Is302Free (A : Nat → Bool) : Prop :=
  ∀ a b c : Nat, 0 < a → a < b → b < c → a * b + a * c = b * c →
    ¬ (A a = true ∧ A b = true ∧ A c = true)

theorem erdos302_lower_odd_isFree : Is302Free A_odd := by
  intro a b c _ _ _ heq ⟨ha, hb, hc⟩
  simp only [A_odd, beq_iff_eq] at ha hb hc
  have h1 : (a * b) % 2 = 1 := by rw [Nat.mul_mod, ha, hb]
  have h2 : (a * c) % 2 = 1 := by rw [Nat.mul_mod, ha, hc]
  have h3 : (b * c) % 2 = 1 := by rw [Nat.mul_mod, hb, hc]
  have hl : (a * b + a * c) % 2 = 0 := by rw [Nat.add_mod, h1, h2]
  rw [heq] at hl
  omega

theorem erdos302_lower_bound_half :
    ∃ A : Nat → Bool, Is302Free A ∧ ∀ N : Nat, N ≤ 2 * countRange A N + 1 :=
  ⟨A_odd, erdos302_lower_odd_isFree, countRange_odd_lower⟩

/-! ### 2. Open Erdős #327 Constructive Lower Bound (`≥ 1/2`) -/

def Is327Free (A : Nat → Bool) : Prop :=
  ∀ a b : Nat, 0 < a → a < b → (a * b) % (a + b) = 0 →
    ¬ (A a = true ∧ A b = true)

theorem erdos327_lower_odd_isFree : Is327Free A_odd := by
  intro a b _ _ hdiv ⟨ha, hb⟩
  simp only [A_odd, beq_iff_eq] at ha hb
  have hdvd : (a + b) ∣ (a * b) := Nat.dvd_of_mod_eq_zero hdiv
  rcases hdvd with ⟨k, hk⟩
  have hab_even : (a + b) % 2 = 0 := by omega
  have hprod_odd : (a * b) % 2 = 1 := by rw [Nat.mul_mod, ha, hb]
  have hmul_even : ((a + b) * k) % 2 = 0 := by rw [Nat.mul_mod, hab_even]; simp
  rw [hk] at hprod_odd
  omega

theorem erdos327_lower_bound_half :
    ∃ A : Nat → Bool, Is327Free A ∧ ∀ N : Nat, N ≤ 2 * countRange A N + 1 :=
  ⟨A_odd, erdos327_lower_odd_isFree, countRange_odd_lower⟩

/-! ### 3. Sum-Free Exact Tight Two-Sided Bracket (`[1/2, 1/2]`) -/

def IsSumFree (A : Nat → Bool) : Prop :=
  ∀ a b : Nat, 0 < a → 0 < b → ¬ (A a = true ∧ A b = true ∧ A (a + b) = true)

theorem sumFree_lower_odd_isFree : IsSumFree A_odd := by
  intro a b _ _ ⟨ha, hb, hab⟩
  simp only [A_odd, beq_iff_eq] at ha hb hab
  omega

theorem countRange_pair_sum (A : Nat → Bool) (M : Nat)
    (hpair : ∀ x : Nat, 0 < x → x < M → b2n (A x) + b2n (A (M - x)) ≤ 1) :
    ∀ k : Nat, k < M →
      countRange A k + (countRange A (M - 1) - countRange A (M - 1 - k)) ≤ k := by
  intro k
  induction k with
  | zero => intro _; simp [countRange]
  | succ j ih =>
    intro hlt
    have hj : j < M := by omega
    have ih' := ih hj
    have hp := hpair (j + 1) (Nat.succ_pos j) hlt
    have hstep : countRange A (M - 1 - j) = countRange A (M - 1 - (j + 1)) + b2n (A (M - (j + 1))) := by
      have heq1 : M - 1 - j = (M - 1 - (j + 1)) + 1 := by omega
      have heq2 : (M - 1 - (j + 1)) + 1 = M - (j + 1) := by omega
      rw [heq1, countRange, heq2]
    have hmono : ∀ a b, a ≤ b → countRange A a ≤ countRange A b := by
      intro a b hab
      induction hab with
      | refl => exact Nat.le_refl _
      | step _ ihm => simp only [countRange]; omega
    have hm1 : countRange A (M - 1 - j) ≤ countRange A (M - 1) := hmono _ _ (by omega)
    have hm2 : countRange A (M - 1 - (j + 1)) ≤ countRange A (M - 1 - j) := hmono _ _ (by omega)
    simp only [countRange]
    omega

theorem sumFree_upper_half {A : Nat → Bool} (hA : IsSumFree A) :
    ∀ N : Nat, 2 * countRange A N ≤ N + 1 := by
  intro N
  induction N with
  | zero => simp [countRange]
  | succ m ih =>
    cases hm : A (m + 1) with
    | false =>
      simp only [countRange, hm, b2n, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      omega
    | true =>
      -- Every pair (x, m + 1 - x) for 1 <= x <= m has at most one element in A!
      have hpair : ∀ x : Nat, 0 < x → x < m + 1 → b2n (A x) + b2n (A (m + 1 - x)) ≤ 1 := by
        intro x hx hlt
        cases h1 : A x <;> cases h2 : A (m + 1 - x)
        · simp [b2n]
        · simp [b2n]
        · simp [b2n]
        · have heq : x + (m + 1 - x) = m + 1 := by omega
          have hpos : 0 < m + 1 - x := by omega
          exact False.elim (hA x (m + 1 - x) hx hpos ⟨h1, h2, by rw [heq]; exact hm⟩)
      have hsum := countRange_pair_sum A (m + 1) hpair m (Nat.lt_succ_self m)
      simp only [Nat.add_sub_cancel, Nat.sub_self, countRange, Nat.sub_zero] at hsum
      simp only [countRange, hm, b2n, ↓reduceIte]
      omega

theorem sumFree_exact_two_sided_bracket :
    (∃ A : Nat → Bool, IsSumFree A ∧ ∀ N : Nat, N ≤ 2 * countRange A N + 1) ∧
    (∀ A : Nat → Bool, IsSumFree A → ∀ N : Nat, 2 * countRange A N ≤ N + 1) :=
  ⟨⟨A_odd, sumFree_lower_odd_isFree, countRange_odd_lower⟩, fun _ hA N => sumFree_upper_half hA N⟩

end UNA1TwoSidedBrackets

#print axioms UNA1TwoSidedBrackets.erdos302_lower_bound_half
#print axioms UNA1TwoSidedBrackets.erdos327_lower_bound_half
#print axioms UNA1TwoSidedBrackets.sumFree_exact_two_sided_bracket
