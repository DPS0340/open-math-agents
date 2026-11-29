import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R2.H1.R1.H2.R1.H1

Credit: @DPS0340
-/

namespace W50P_Erdos142_variantslowerR2H1R2H3R2H1R1H2R1H1

open Filter

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R1_H2_R1.H1 := by
  intro C
  have hlog : Filter.Tendsto (fun p : ℕ => Real.log (p : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (max 1 C)] with p hp
  have h1 : (1 : ℝ) ≤ Real.log (p : ℝ) := le_trans (le_max_left _ _) hp
  have hC : C ≤ Real.log (p : ℝ) := le_trans (le_max_right _ _) hp
  have hlog_pos : 0 < Real.log (p : ℝ) := by linarith
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hpow : Real.log (p : ℝ) ^ 6 = Real.log (p : ℝ) ^ 5 * Real.log (p : ℝ) := by ring
  have hpow_lo_pos : 0 < Real.log (p : ℝ) ^ 5 := pow_pos hlog_pos 5
  have hpow_hi_pos : 0 < Real.log (p : ℝ) ^ 6 := pow_pos hlog_pos 6
  rw [div_le_div_iff₀ hpow_hi_pos hpow_lo_pos, hpow]
  have hmul : C * (p : ℝ) ≤ (p : ℝ) * Real.log (p : ℝ) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hmul hpow_lo_pos.le]

end W50P_Erdos142_variantslowerR2H1R2H3R2H1R1H2R1H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R1_H2_R1.H1 :=
  W50P_Erdos142_variantslowerR2H1R2H3R2H1R1H2R1H1.sol
