import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R1_H1_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R2.H3.R1.H1.R1.H1.R1.H1

Credit: @DPS0340
-/

namespace W46P_Erdos396_R1H2R1H2R3H2R2H3R1H1R1H1R1H1

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R1_H1_R1.H1 := by
  intro N p
  constructor
  · intro h
    by_contra hle
    have h1 : p ≤ Nat.sqrt N := Nat.le_of_not_lt hle
    have h2 : p * p ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul h1 h1
    have h3 : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    nlinarith
  · intro h
    have h1 : Nat.sqrt N + 1 ≤ p := h
    have h2 : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
    have h3 : (Nat.sqrt N + 1) * (Nat.sqrt N + 1) ≤ p * p := Nat.mul_le_mul h1 h1
    nlinarith

end W46P_Erdos396_R1H2R1H2R3H2R2H3R1H1R1H1R1H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R1_H1_R1.H1 :=
  W46P_Erdos396_R1H2R1H2R3H2R2H3R1H1R1H1R1H1.sol
