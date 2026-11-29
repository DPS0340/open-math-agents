import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3_H2_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H1.R3.H2.R1.H2.R1.H2

Credit: @DPS0340
-/

namespace W46P_Erdos142_variantslowerR1H2R3H1R3H1R3H2R1H2R1H2

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3_H2_R1_H2_R1.H2 := by
  intro ε hε
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨(Real.log 3) ^ ε, Real.rpow_pos_of_pos hlog3 ε, ?_⟩
  intro j _
  have hcast : (((3 ^ (2 ^ j) : ℕ) : ℝ)) = (3 : ℝ) ^ (2 ^ j : ℕ) := by push_cast; rfl
  rw [hcast, Real.log_pow, Real.mul_rpow (Nat.cast_nonneg _) hlog3.le, mul_comm]

end W46P_Erdos142_variantslowerR1H2R3H1R3H1R3H2R1H2R1H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3_H2_R1_H2_R1.H2 :=
  W46P_Erdos142_variantslowerR1H2R3H1R3H1R3H2R1H2R1H2.sol
