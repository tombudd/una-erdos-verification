-- Externally assisted reference prototype for UNA-1 / Apollo native reconstruction
-- Conjecture ID: modular_gcd_shift_period
-- Family: modular_periodicity
-- Zero-LLM / Zero-Qwen deterministic CEGIS kernel-feedback proof artifact

theorem modular_gcd_shift_period (b M : Nat) :
    Nat.gcd (b + M) M = Nat.gcd b M := by
  simp [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_right, Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_right, Nat.gcd_add_self_left, Nat.gcd_add_self_right, Nat.gcd_self_add_left, Nat.gcd_self_add_right]
