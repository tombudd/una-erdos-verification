-- Externally assisted reference prototype for UNA-1 / Apollo native reconstruction
-- Conjecture ID: induction_triangular_sum
-- Family: arithmetic_induction
-- Zero-LLM / Zero-Qwen deterministic CEGIS kernel-feedback proof artifact

def triSum : Nat → Nat
  | 0 => 0
  | n + 1 => triSum n + (n + 1)

theorem triangular_sum_closed_form (n : Nat) :
    2 * triSum n = n * (n + 1) := by
  induction n with
  | zero => simp [triSum]
  | succ k ih =>
    simp [triSum, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] at ih ⊢
    omega
