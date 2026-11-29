import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R2.H1.R1.H1.R2.H2

Credit: @DPS0340
-/

namespace W69P_Erdos1052_R1H2R1H1R1H3R1H2R2H1R1H1R2H2

theorem sol : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R2.H2 := by
  intro h
  exfalso
  apply h
  intro k
  obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (k + 1)
  exact ⟨p, by omega, hp2⟩

end W69P_Erdos1052_R1H2R1H1R1H3R1H2R2H1R1H1R2H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R2.H2 :=
  W69P_Erdos1052_R1H2R1H1R1H3R1H2R2H1R1H1R2H2.sol
