import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R1_H1_R1
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H1.R1.H1.R1.H1

Credit: @DPS0340
-/

namespace W33P_Erdos142_variantslowerR1H2R1H1R2H1R1H1R1H1

open scoped BigOperators

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R1_H1_R1.H1 := by
  intro M f
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_eq_sum_range]

end W33P_Erdos142_variantslowerR1H2R1H1R2H1R1H1R1H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R1_H1_R1.H1 :=
  W33P_Erdos142_variantslowerR1H2R1H1R2H1R1H1R1H1.sol
