import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R2_H2_R1_H1_R1
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R1.H2.R2.H2.R1.H1.R1.H2

Credit: @DPS0340
-/

namespace W46P_Erdos142_variantslowerR1H2R2H1R1H2R2H2R1H1R1H2

open Filter

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R2_H2_R1_H1_R1.H2 := by
  refine Filter.eventually_atTop.mpr ⟨3, fun p hp => ?_⟩
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlt : Real.exp 1 < (p : ℝ) := by
    have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith [Real.exp_one_lt_d9]
  exact ((Real.lt_log_iff_exp_lt hppos).mpr hlt).le

end W46P_Erdos142_variantslowerR1H2R2H1R1H2R2H2R1H1R1H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R2_H2_R1_H1_R1.H2 :=
  W46P_Erdos142_variantslowerR1H2R2H1R1H2R2H2R1H1R1H2.sol
