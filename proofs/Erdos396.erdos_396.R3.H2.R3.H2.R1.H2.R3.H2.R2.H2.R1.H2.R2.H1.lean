import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R2_H2_R1_H2_R2
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R3.H2.R2.H2.R1.H2.R2.H1

Credit: @DPS0340
-/

namespace W34P_Erdos396_R3H2R3H2R1H2R3H2R2H2R1H2R2H1

theorem sol : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R2_H2_R1_H2_R2.H1 := by
  intro p m v hp hnd
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · rw [← Nat.factorization_def m hp]
    by_contra hlt
    exact hnd ((hp.pow_dvd_iff_le_factorization hm0).mpr (by omega))

end W34P_Erdos396_R3H2R3H2R1H2R3H2R2H2R1H2R2H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R2_H2_R1_H2_R2.H1 :=
  W34P_Erdos396_R3H2R3H2R1H2R3H2R2H2R1H2R2H1.sol
