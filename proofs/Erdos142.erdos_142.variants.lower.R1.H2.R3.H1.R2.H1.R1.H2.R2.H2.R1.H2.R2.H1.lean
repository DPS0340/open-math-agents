import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R1_H2_R2
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H2.R2.H2.R1.H2.R2.H1

Credit: @DPS0340
-/

namespace W73P_Erdos142_variantslowerR1H2R3H1R2H1R1H2R2H2R1H2R2H1

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R1_H2_R2.H1 :=
  fun _ _ hx => (Nat.le_floor_iff hx).symm

end W73P_Erdos142_variantslowerR1H2R3H1R2H1R1H2R2H2R1H2R2H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R1_H2_R2.H1 :=
  W73P_Erdos142_variantslowerR1H2R3H1R2H1R1H2R2H2R1H2R2H1.sol
