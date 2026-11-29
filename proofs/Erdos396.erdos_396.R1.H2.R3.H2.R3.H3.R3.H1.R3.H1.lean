import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R3
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R3.H1.R3.H1

Credit: @DPS0340
-/

namespace W66P_Erdos396_R1H2R3H2R3H3R3H1R3H1

open scoped BigOperators

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R3.H1 := by
  intro p n hp
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpos : 0 < p ^ j := pow_pos hp.pos j
  have hdiv : n = p ^ j * (n / p ^ j) + n % p ^ j := (Nat.div_add_mod n (p ^ j)).symm
  have hmod : n % p ^ j < p ^ j := Nat.mod_lt n hpos
  have h2n : 2 * n = p ^ j * (2 * (n / p ^ j)) + 2 * (n % p ^ j) := by linarith
  split_ifs with h
  · have hlt1 : 2 * (n % p ^ j) - p ^ j < p ^ j := by omega
    have heq : 2 * n = p ^ j * (2 * (n / p ^ j) + 1) + (2 * (n % p ^ j) - p ^ j) := by
      rw [h2n, mul_add, mul_one]; omega
    have hq : (2 * n) / p ^ j = 2 * (n / p ^ j) + 1 := by
      rw [heq, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt1, Nat.add_zero]
    omega
  · have hlt2 : 2 * (n % p ^ j) < p ^ j := by omega
    have hq : (2 * n) / p ^ j = 2 * (n / p ^ j) := by
      rw [h2n, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt2, Nat.add_zero]
    omega

end W66P_Erdos396_R1H2R3H2R3H3R3H1R3H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R3.H1 :=
  W66P_Erdos396_R1H2R3H2R3H3R3H1R3H1.sol
