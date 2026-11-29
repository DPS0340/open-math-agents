import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H1_R2_H2_R2
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R1.H1.R2.H2.R2.H1

Credit: @DPS0340
-/

namespace W25P_Erdos142_variantslowerR2H1R2H3R1H1R2H2R2H1

open Filter

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H1_R2_H2_R2.H1 := by
  intro C
  have hlog : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (max 1 (32 * C))] with N hN
  have h1 : (1 : ℝ) ≤ Real.log (N : ℝ) := le_trans (le_max_left _ _) hN
  have hC : 32 * C ≤ Real.log (N : ℝ) := le_trans (le_max_right _ _) hN
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hpow5 : Real.log (N : ℝ) ^ 5 = Real.log (N : ℝ) ^ 4 * Real.log (N : ℝ) := by ring
  have hpow4_pos : 0 < Real.log (N : ℝ) ^ 4 := pow_pos hlog_pos 4
  have hsimp : 32 * (C * (N : ℝ) / Real.log (N : ℝ) ^ 5) * Real.log (N : ℝ) ^ 4 =
      (32 * C) * (N : ℝ) / Real.log (N : ℝ) := by
    rw [hpow5]
    field_simp [hlog_pos.ne', hpow4_pos.ne']
  rw [hsimp, div_le_iff₀ hlog_pos]
  nlinarith

end W25P_Erdos142_variantslowerR2H1R2H3R1H1R2H2R2H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H1_R2_H2_R2.H1 :=
  W25P_Erdos142_variantslowerR2H1R2H3R1H1R2H2R2H1.sol
