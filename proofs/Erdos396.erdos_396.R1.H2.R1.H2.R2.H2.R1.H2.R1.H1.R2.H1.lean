import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R2.H1

Credit: @DPS0340
-/

namespace W24P_Erdos396_R1H2R1H2R2H2R1H2R1H1R2H1

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2.H1 := by
  intro x p hdvd hle
  obtain ⟨q, rfl⟩ := hdvd
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · rw [Nat.mul_div_cancel_left _ hp] at hle
    rw [sq]
    nlinarith

end W24P_Erdos396_R1H2R1H2R2H2R1H2R1H1R2H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2.H1 :=
  W24P_Erdos396_R1H2R1H2R2H2R1H2R1H1R2H1.sol
