import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R3_H2_R1_H1_R1
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R2.H1.R3.H2.R1.H1.R1.H1

Credit: @DPS0340
-/

namespace W72P_Erdos142_variantslowerR2H1R1H2R1H1R2H1R3H2R1H1R1H1

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R3_H2_R1_H1_R1.H1 :=
  fun _ _ hx => (Nat.le_floor_iff hx).symm

end W72P_Erdos142_variantslowerR2H1R1H2R1H1R2H1R3H2R1H1R1H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R3_H2_R1_H1_R1.H1 :=
  W72P_Erdos142_variantslowerR2H1R1H2R1H1R2H1R3H2R1H1R1H1.sol
