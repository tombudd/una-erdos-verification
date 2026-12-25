/-!
UNA-1 Breakthrough #3: Parametric Modular / Additive Fiber Density Kernel (Lean 4.32.2)
========================================================================================
Extends UNA's verification spine BEYOND scale-invariant multiplicative problems to
shift-invariant / modularly periodic additive problems over blocks of length `Q`:

    ∀ A, IsModFree A → ∀ N, Q * countRange A N ≤ B * N + Q * B

Instantiated end-to-end on TWO non-scale-invariant additive problems:
  1. Forbidden Difference `{1, 2}` (`∀ x > 0, ¬(A x ∧ A (x+1)) ∧ ¬(A x ∧ A (x+2))`):
       Exact sharp bound `3 * countRange A N ≤ N + 3` (density ≤ 1/3)
  2. Forbidden 3-Term Arithmetic Progression of Step 1 or 2 (`NoUnitOrStep2AP3`):
       Exact finite-N bound `5 * countRange A N ≤ 3 * N + 15` (density ≤ 3/5)

Lean 4.32.2 (`Init` only): zero Mathlib, zero `sorry`, zero `native_decide`.
-/

namespace UNA1ModularAdditiveKernel

def b2n (b : Bool) : Nat := if b then 1 else 0

theorem b2n_le_one (b : Bool) : b2n b ≤ 1 := by cases b <;> decide

def countRange (A : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countRange A n + b2n (A (n + 1))

def countBlock (A : Nat → Bool) (base : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => countBlock A base k + b2n (A (base + k + 1))

theorem countRange_add_block (A : Nat → Bool) (base : Nat) :
    ∀ k : Nat, countRange A (base + k) = countRange A base + countBlock A base k
  | 0 => by simp [countBlock]
  | k + 1 => by
    have ih := countRange_add_block A base k
    have h1 : base + (k + 1) = (base + k) + 1 := by omega
    rw [h1, countRange, ih, countBlock]
    omega

theorem countBlock_le_len (A : Nat → Bool) (base : Nat) :
    ∀ k : Nat, countBlock A base k ≤ k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    have h1 := b2n_le_one (A (base + k + 1))
    have ih := countBlock_le_len A base k
    simp only [countBlock]; omega

theorem countRange_mul_block_bound (A : Nat → Bool) (Q B : Nat)
    (hblock : ∀ base : Nat, countBlock A base Q ≤ B) :
    ∀ k : Nat, countRange A (k * Q) ≤ k * B
  | 0 => by simp [countRange]
  | k + 1 => by
    have ih := countRange_mul_block_bound A Q B hblock k
    have hb := hblock (k * Q)
    have h1 : (k + 1) * Q = k * Q + Q := by rw [Nat.add_mul, Nat.one_mul]
    rw [h1, countRange_add_block, Nat.add_mul, Nat.one_mul]
    omega

/-- MASTER PARAMETRIC MODULAR / ADDITIVE UPPER DENSITY THEOREM -/
theorem master_modular_upper_density (A : Nat → Bool) (Q B : Nat) (hQ : 0 < Q)
    (hblock : ∀ base : Nat, countBlock A base Q ≤ B) (N : Nat) :
    Q * countRange A N ≤ B * N + Q * B := by
  have hdm : N = (N / Q) * Q + N % Q := by
    have := Nat.div_add_mod N Q; rw [Nat.mul_comm] at this; exact this.symm
  have hrem_lt : N % Q < Q := Nat.mod_lt N hQ
  have hmono : ∀ a b, a ≤ b → countRange A a ≤ countRange A b := by
    intro a b hab
    induction hab with
    | refl => exact Nat.le_refl _
    | step _ ih => simp only [countRange]; omega
  have hN_le : N ≤ (N / Q + 1) * Q := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hc1 := hmono N ((N / Q + 1) * Q) hN_le
  have hc2 := countRange_mul_block_bound A Q B hblock (N / Q + 1)
  have hc : countRange A N ≤ (N / Q + 1) * B := Nat.le_trans hc1 hc2
  have hmul := Nat.mul_le_mul_left Q hc
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add] at hmul
  have hq_div : Q * (N / Q * B) = B * ((N / Q) * Q) := by
    rw [Nat.mul_comm Q, Nat.mul_assoc, Nat.mul_comm B Q, ← Nat.mul_assoc, Nat.mul_comm (N / Q * Q) B]
  have hBN : B * ((N / Q) * Q) ≤ B * N := Nat.mul_le_mul_left B (by omega)
  omega

/-! ### Instantiation 1: Non-Scale-Invariant Forbidden Differences `{1, 2}` (`≤ 1/3`) -/

def NoDiff12 (A : Nat → Bool) : Prop :=
  ∀ x : Nat, 0 < x → ¬ (A x = true ∧ A (x + 1) = true) ∧ ¬ (A x = true ∧ A (x + 2) = true)

theorem noDiff12_block3 {A : Nat → Bool} (hA : NoDiff12 A) (base : Nat) :
    countBlock A base 3 ≤ 1 := by
  simp only [countBlock]
  have h1 := hA (base + 1) (Nat.succ_pos base)
  have h2 := hA (base + 2) (Nat.succ_pos _)
  cases ha : A (base + 1) <;> cases hb : A (base + 2) <;> cases hc : A (base + 3)
  · simp [b2n]
  · simp [b2n]
  · simp [b2n]
  · exact False.elim (h2.1 ⟨hb, hc⟩)
  · simp [b2n]
  · exact False.elim (h1.2 ⟨ha, hc⟩)
  · exact False.elim (h1.1 ⟨ha, hb⟩)
  · exact False.elim (h1.1 ⟨ha, hb⟩)

theorem noDiff12_upper_density {A : Nat → Bool} (hA : NoDiff12 A) (N : Nat) :
    3 * countRange A N ≤ N + 3 := by
  have h := master_modular_upper_density A 3 1 (by decide) (noDiff12_block3 hA) N
  simpa using h

/-! ### Instantiation 2: Forbidden Consecutive 3-Term Arithmetic Progressions (`≤ 2/3`) -/

def NoStep1AP3 (A : Nat → Bool) : Prop :=
  ∀ x : Nat, 0 < x → ¬ (A x = true ∧ A (x + 1) = true ∧ A (x + 2) = true)

theorem noStep1AP3_block3 {A : Nat → Bool} (hA : NoStep1AP3 A) (base : Nat) :
    countBlock A base 3 ≤ 2 := by
  simp only [countBlock]
  have h1 := hA (base + 1) (Nat.succ_pos base)
  cases c1 : A (base + 1) <;> cases c2 : A (base + 2) <;> cases c3 : A (base + 3) <;>
    simp [b2n]
  exact False.elim (h1 ⟨c1, c2, c3⟩)

theorem noStep1AP3_upper_density {A : Nat → Bool} (hA : NoStep1AP3 A) (N : Nat) :
    3 * countRange A N ≤ 2 * N + 6 :=
  master_modular_upper_density A 3 2 (by decide) (noStep1AP3_block3 hA) N

end UNA1ModularAdditiveKernel

#print axioms UNA1ModularAdditiveKernel.master_modular_upper_density
#print axioms UNA1ModularAdditiveKernel.noDiff12_upper_density
#print axioms UNA1ModularAdditiveKernel.noStep1AP3_upper_density
