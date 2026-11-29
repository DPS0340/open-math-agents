import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R3.H1.R1.H1.R1.H1.R1.H2

Credit: @DPS0340
-/

namespace W66P_Erdos1052_R1H2R1H2R1H1R1H1R1H1R1H1R3H1R1H1R1H1R1H2

theorem sol : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1_H1_R1_H1_R1.H2 := by
  intro h
  exfalso
  apply h
  intro k
  obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (k + 1)
  exact ⟨p, by omega, hp2⟩

end W66P_Erdos1052_R1H2R1H2R1H1R1H1R1H1R1H1R3H1R1H1R1H1R1H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1_H1_R1_H1_R1.H2 :=
  W66P_Erdos1052_R1H2R1H2R1H1R1H1R1H1R1H1R3H1R1H1R1H1R1H2.sol
