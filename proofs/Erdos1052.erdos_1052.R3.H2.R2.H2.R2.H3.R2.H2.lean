import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2
import Mathlib

-- Credit: @DPS0340

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2.H2 := by
  intro p e hp he
  rcases he with ⟨k, rfl⟩
  have hsq : p ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod, hp]
  have hpow : p ^ (2 * k + 1) % 3 = 2 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq, hp]
    norm_num
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hpow]
