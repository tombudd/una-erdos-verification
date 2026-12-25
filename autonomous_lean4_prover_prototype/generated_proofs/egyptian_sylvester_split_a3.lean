-- Externally assisted reference prototype for UNA-1 / Apollo native reconstruction
-- Conjecture ID: egyptian_sylvester_a3
-- Family: egyptian_fraction
-- Zero-LLM / Zero-Qwen deterministic CEGIS kernel-feedback proof artifact

theorem egyptian_sylvester_split_a3 (n : Nat) :
    (n + 3) * (n * (n + 3)) = n * (n * (n + 3) + 3 * (n + 3)) := by
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  try omega
