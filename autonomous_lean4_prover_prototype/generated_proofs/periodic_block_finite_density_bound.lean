-- Externally assisted reference prototype for UNA-1 / Apollo native reconstruction
-- Conjecture ID: density_periodic_block_finite_bound
-- Family: asymptotic_density
-- Zero-LLM / Zero-Qwen deterministic CEGIS kernel-feedback proof artifact

theorem periodic_block_finite_density_bound (N M r c : Nat) (hM : M ≥ 1) (hr : r ≤ M) :
    (N / M) * r + c ≤ N + c := by
  have h_mon : (N / M) * r ≤ (N / M) * M := Nat.mul_le_mul_left (N / M) hr
  have h_div : (N / M) * M ≤ N := Nat.div_mul_le_self N M
  omega
