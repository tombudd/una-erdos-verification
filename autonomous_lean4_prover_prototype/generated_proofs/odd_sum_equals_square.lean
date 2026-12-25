-- Externally assisted reference prototype for UNA-1 / Apollo native reconstruction
-- Conjecture ID: induction_odd_sum_square
-- Family: arithmetic_induction
-- Zero-LLM / Zero-Qwen deterministic CEGIS kernel-feedback proof artifact

def oddSum : Nat → Nat
  | 0 => 0
  | n + 1 => oddSum n + (2 * n + 1)

theorem odd_sum_equals_square (n : Nat) :
    oddSum n = n * n := by
  induction n with
  | zero => simp [oddSum]
  | succ k ih =>
    simp [oddSum, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] at ih ⊢
    omega
