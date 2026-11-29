import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R3
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H2.R3.H1

Credit: @DPS0340
-/

namespace W59P_Erdos396_R1H2R1H2R2H2R1H2R3H1

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R3.H1 := by
  intro n k p hp hdvd
  induction k with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    simpa using hdvd
  | succ k ih =>
    rw [Nat.descFactorial_succ] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨k + 1, le_rfl, h1⟩
    · obtain ⟨i, hi, hidvd⟩ := ih h2
      exact ⟨i, by omega, hidvd⟩

end W59P_Erdos396_R1H2R1H2R2H2R1H2R3H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R3.H1 :=
  W59P_Erdos396_R1H2R1H2R2H2R1H2R3H1.sol
