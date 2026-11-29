import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R2_H2_R2
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R3.H2.R2.H2.R2.H1

Credit: @DPS0340
-/

namespace W53P_Erdos142_variantslowerR1H2R2H1R3H2R2H2R2H1

open Filter

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R2_H2_R2.H1 := by
  intro C c ε hc hε
  have hlog : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ ε) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hε).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hmul : Filter.Tendsto (fun N : ℕ => (c / 2) * Real.log (N : ℝ) ^ ε) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) hlog
  filter_upwards [hmul.eventually_ge_atTop (Real.log (max 1 C))] with N hN
  have hC : C ≤ Real.exp ((c / 2) * Real.log (N : ℝ) ^ ε) := by
    calc C ≤ max 1 C := le_max_right 1 C
      _ = Real.exp (Real.log (max 1 C)) := (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 C))).symm
      _ ≤ Real.exp ((c / 2) * Real.log (N : ℝ) ^ ε) := Real.exp_le_exp.mpr hN
  have h1 : C * Real.exp (-c * Real.log (N : ℝ) ^ ε) ≤ Real.exp (-(c / 2) * Real.log (N : ℝ) ^ ε) := by
    calc C * Real.exp (-c * Real.log (N : ℝ) ^ ε)
        ≤ Real.exp ((c / 2) * Real.log (N : ℝ) ^ ε) * Real.exp (-c * Real.log (N : ℝ) ^ ε) :=
          mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
      _ = Real.exp ((c / 2) * Real.log (N : ℝ) ^ ε + -c * Real.log (N : ℝ) ^ ε) := (Real.exp_add _ _).symm
      _ = Real.exp (-(c / 2) * Real.log (N : ℝ) ^ ε) := by congr 1; ring
  have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) N)
  linarith

end W53P_Erdos142_variantslowerR1H2R2H1R3H2R2H2R2H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R2_H2_R2.H1 :=
  W53P_Erdos142_variantslowerR1H2R2H1R3H2R2H2R2H1.sol
