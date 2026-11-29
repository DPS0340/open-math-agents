import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R1_H1_R2_H3_R1
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R3.H2.R2.H1.R1.H1.R2.H3.R1.H2

Credit: @DPS0340
-/

namespace W38P_Erdos142_variantslowerR3H2R2H1R1H1R2H3R1H2

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R1_H1_R2_H3_R1.H2 := by
  intro q hq _ E hE
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_pos hE hqpos

end W38P_Erdos142_variantslowerR3H2R2H1R1H1R2H3R1H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R1_H1_R2_H3_R1.H2 :=
  W38P_Erdos142_variantslowerR3H2R2H1R1H1R2H3R1H2.sol
