import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R2_H2_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R1.H2.R1.H2.R2.H2.R1.H1

Credit: @DPS0340
-/

namespace W20P_Erdos396_R3H2R1H2R2H3R1H2R1H2R2H2R1H1

theorem sol : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro p X hp
  conv_lhs =>
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' (b := 2 * X + 1) hp (by have := Nat.log_le_self p (X + X); omega)]
  refine Finset.card_le_card fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_Ico] at hj ⊢
  omega

end W20P_Erdos396_R3H2R1H2R2H3R1H2R1H2R2H2R1H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R2_H2_R1.H1 :=
  W20P_Erdos396_R3H2R1H2R2H3R1H2R1H2R2H2R1H1.sol
