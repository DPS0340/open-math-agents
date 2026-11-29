import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2_H2_R2_H2_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R2.H2.R2.H2.R1.H2

Credit: @DPS0340
-/

namespace W78P_Erdos1052_R1H2R1H1R1H2R1H4R1H4R1H2R1H3R2H2R2H2R1H2

theorem sol : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2_H2_R2_H2_R1.H2 := by
  intro h
  exfalso
  apply h
  intro k
  obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (k + 1)
  exact ⟨p, by omega, hp2⟩

end W78P_Erdos1052_R1H2R1H1R1H2R1H4R1H4R1H2R1H3R2H2R2H2R1H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2_H2_R2_H2_R1.H2 :=
  W78P_Erdos1052_R1H2R1H1R1H2R1H4R1H4R1H2R1H3R2H2R2H2R1H2.sol
