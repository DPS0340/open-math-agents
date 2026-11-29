import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2

Credit: @DPS0340
-/

namespace W56P_Erdos142_variantslowerR1H2R3H1R1H1R2H2R1H2R1H2R1H2

open Real

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro k b C c ε hb hε hbound m hm
  have hbm2 : 2 ≤ b ^ m := by
    calc 2 ≤ b := hb
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ m := Nat.pow_le_pow_right (by omega) hm
  have h := hbound (b ^ m) hbm2
  have hlog_eq : Real.log ((b ^ m : ℕ) : ℝ) ^ ε = Real.log (b : ℝ) ^ ε * (m : ℝ) ^ ε := by
    rw [Nat.cast_pow, Real.log_pow]
    rw [Real.mul_rpow (Nat.cast_nonneg m) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b)))]
    ring
  rw [hlog_eq] at h
  have heq : -(c * Real.log (b : ℝ) ^ ε) * (m : ℝ) ^ ε = -c * (Real.log (b : ℝ) ^ ε * (m : ℝ) ^ ε) := by ring
  rw [heq]
  exact h

end W56P_Erdos142_variantslowerR1H2R3H1R1H1R2H2R1H2R1H2R1H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1.H2 :=
  W56P_Erdos142_variantslowerR1H2R3H1R1H1R2H2R1H2R1H2R1H2.sol
