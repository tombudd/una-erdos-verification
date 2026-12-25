-- Externally assisted reference prototype for UNA-1 / Apollo native reconstruction
-- Conjecture ID: density_asymptotic_upper_limit
-- Family: asymptotic_density
-- Zero-LLM / Zero-Qwen deterministic CEGIS kernel-feedback proof artifact

theorem periodic_block_asymptotic_upper_limit (S : Nat → Nat) (M r k : Nat) (hM : M ≥ 1) (hr : r ≤ M) (hk : k ≥ 1) (hS : ∀ N, S N ≤ (N / M) * r + M) :
    ∃ N0 : Nat, ∀ N : Nat, N ≥ N0 → k * (M * S N) ≤ k * (r * N) + M * N := by
  refine ⟨k * M, ?_⟩
  intro N hN
  have h1 : S N ≤ (N / M) * r + M := hS N
  have h2 : M * S N ≤ M * ((N / M) * r + M) := Nat.mul_le_mul_left M h1
  have h3 : k * (M * S N) ≤ k * (M * ((N / M) * r + M)) := Nat.mul_le_mul_left k h2
  have h4 : M * (N / M) ≤ N := Nat.mul_div_le N M
  have h5 : (M * (N / M)) * r ≤ N * r := Nat.mul_le_mul_right r h4
  have h6 : k * ((M * (N / M)) * r) ≤ k * (N * r) := Nat.mul_le_mul_left k h5
  have h7 : M * (k * M) ≤ M * N := Nat.mul_le_mul_left M hN
  have h8 : k * ((M * (N / M)) * r) + M * (k * M) ≤ k * (N * r) + M * N := Nat.add_le_add h6 h7
  have h_eq1 : k * (M * ((N / M) * r + M)) = k * ((M * (N / M)) * r) + M * (k * M) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  have h_eq2 : k * (N * r) + M * N = k * (r * N) + M * N := by
    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  rw [h_eq1] at h3
  rw [h_eq2] at h8
  exact Nat.le_trans h3 h8
