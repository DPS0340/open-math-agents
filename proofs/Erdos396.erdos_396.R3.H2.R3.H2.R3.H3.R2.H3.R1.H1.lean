import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R2_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R2_H3_R1.H1 := by
  intro p n j hp
  set M := p ^ j
  have hM : 0 < M := pow_pos hp j
  have hdiv := Nat.div_add_mod n M
  have hr : n % M < M := Nat.mod_lt n hM
  split_ifs with hcarry
  · have h2n : 2 * n = (2 * (n % M) - M) + M * (2 * (n / M) + 1) := by
      have := hdiv
      have : M * (2 * (n / M) + 1) = 2 * (M * (n / M)) + M := by ring
      omega
    have hlt : 2 * (n % M) - M < M := by omega
    rw [h2n, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt hlt]
    omega
  · have h2n : 2 * n = 2 * (n % M) + M * (2 * (n / M)) := by
      have := hdiv
      have : M * (2 * (n / M)) = 2 * (M * (n / M)) := by ring
      omega
    have hlt : 2 * (n % M) < M := by omega
    rw [h2n, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt hlt]
    omega
