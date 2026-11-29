import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R2.H2.R3.H3

Credit: @DPS0340
-/

namespace W79P_Erdos396_R2H2R2H2R2H2R2H2R2H2R3H3

theorem sol : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3.H3 := by
  intro n p i _ _ hmod
  refine ⟨n / p, ?_⟩
  have := Nat.div_add_mod n p
  omega

end W79P_Erdos396_R2H2R2H2R2H2R2H2R2H2R3H3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3.H3 :=
  W79P_Erdos396_R2H2R2H2R2H2R2H2R2H2R3H3.sol
