import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1_H2_R2
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R3.H3.R1.H2.R2.H1

Credit: @DPS0340
-/

namespace W24P_Erdos396_R1H2R1H3R3H1R3H3R1H2R2H1

open scoped BigOperators

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1_H2_R2.H1 := by
  intro a L p
  induction L with
  | zero => simp
  | succ L ih =>
    have hne1 : a + L + 1 ≠ 0 := by omega
    have hne2 : (a + L).descFactorial L ≠ 0 := (Nat.descFactorial_pos.mpr (by omega)).ne'
    have heq : (a + (L + 1)).descFactorial (L + 1) = (a + L + 1) * (a + L).descFactorial L := by
      rw [show a + (L + 1) = (a + L) + 1 by omega, Nat.succ_descFactorial_succ]
    rw [heq, Nat.factorization_mul hne1 hne2, Finsupp.coe_add, Pi.add_apply,
        Finset.sum_range_succ, ih, add_comm]

end W24P_Erdos396_R1H2R1H3R3H1R3H3R1H2R2H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1_H2_R2.H1 :=
  W24P_Erdos396_R1H2R1H3R3H1R3H3R1H2R2H1.sol
