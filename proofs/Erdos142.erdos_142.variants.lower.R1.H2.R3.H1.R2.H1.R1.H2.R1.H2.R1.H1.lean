import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H2.R1.H2.R1.H1

Credit: @DPS0340
-/

namespace W54P_Erdos142_variantslowerR1H2R3H1R2H1R1H2R1H2R1H1

open scoped BigOperators

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro a d M S δ η hM hδ hsum
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hcard_eq : (Finset.Icc 1 M).card = M := by simp
  have hsum_eq : ∑ j ∈ Finset.Icc 1 M, ((if a + j * d ∈ S then (1 : ℝ) else 0) - δ) =
      (((Finset.Icc 1 M).filter (fun j => a + j * d ∈ S)).card : ℝ) - δ * (M : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, hcard_eq, nsmul_eq_mul]
    ring
  rw [hsum_eq] at hsum
  have hmul : δ * (1 + η) * (M : ℝ) ≤
      (((Finset.Icc 1 M).filter (fun j => a + j * d ∈ S)).card : ℝ) := by
    linarith
  exact (le_div_iff₀ hMpos).mpr hmul

end W54P_Erdos142_variantslowerR1H2R3H1R2H1R1H2R1H2R1H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R1.H1 :=
  W54P_Erdos142_variantslowerR1H2R3H1R2H1R1H2R1H2R1H1.sol
