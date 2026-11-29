import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2
  rw [← ZMod.natCast_eq_zero_iff]
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow]
  have h1 : ((3 : ZMod 257) ^ 2) = 9 := by decide
  have h2 : ((3 : ZMod 257) ^ 4) = 81 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h1]; decide
  have h3 : ((3 : ZMod 257) ^ 8) = 136 := by
    rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, h2]; decide
  have h4 : ((3 : ZMod 257) ^ 16) = 249 := by
    rw [show (16 : ℕ) = 8 * 2 by rfl, pow_mul, h3]; decide
  have h5 : ((3 : ZMod 257) ^ 32) = 64 := by
    rw [show (32 : ℕ) = 16 * 2 by rfl, pow_mul, h4]; decide
  have h6 : ((3 : ZMod 257) ^ 64) = 241 := by
    rw [show (64 : ℕ) = 32 * 2 by rfl, pow_mul, h5]; decide
  have h7 : ((3 : ZMod 257) ^ 128) = 256 := by
    rw [show (128 : ℕ) = 64 * 2 by rfl, pow_mul, h6]; decide
  change (1 : ZMod 257) + (3 : ZMod 257) ^ 128 = 0
  rw [h7]
  decide
