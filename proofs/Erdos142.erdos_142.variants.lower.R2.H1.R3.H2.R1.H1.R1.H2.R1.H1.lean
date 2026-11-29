import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H1_R1_H2_R1.H1 := by
  intro a A c x ha ha1 hA hc hax
  have hax_pos : 0 < a * x := by linarith
  have hx_pos : 0 < x := by nlinarith
  have hle : a * x ≤ x := by nlinarith
  have hlog_nonneg : 0 ≤ Real.log (a * x) := Real.log_nonneg hax
  have hlog_le : Real.log (a * x) ≤ Real.log x := Real.log_le_log hax_pos hle
  have hrpow : Real.log (a * x) ^ A ≤ Real.log x ^ A := Real.rpow_le_rpow hlog_nonneg hlog_le hA
  have hmul : c * Real.log (a * x) ^ A ≤ c * Real.log x ^ A := mul_le_mul_of_nonneg_left hrpow hc
  exact Real.exp_le_exp.mpr (by linarith)
