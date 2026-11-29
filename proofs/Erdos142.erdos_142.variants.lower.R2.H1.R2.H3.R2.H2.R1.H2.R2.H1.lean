import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1_H2_R2
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R2.H2.R1.H2.R2.H1

Credit: @DPS0340
-/

namespace W80P_Erdos142_variantslowerR2H1R2H3R2H2R1H2R2H1

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1_H2_R2.H1 :=
  fun _ _ hx => (Nat.le_floor_iff hx).symm

end W80P_Erdos142_variantslowerR2H1R2H3R2H2R1H2R2H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1_H2_R2.H1 :=
  W80P_Erdos142_variantslowerR2H1R2H3R2H2R1H2R2H1.sol
