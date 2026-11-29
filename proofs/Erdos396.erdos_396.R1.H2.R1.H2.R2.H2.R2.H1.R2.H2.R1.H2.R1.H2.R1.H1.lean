import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R2.H2.R1.H2.R1.H2.R1.H1

Credit: @DPS0340
-/

namespace W66P_Erdos396_R1H2R1H2R2H2R2H1R2H2R1H2R1H2R1H1

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro p m r hle
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [pow_succ]
  · set rem := m % p ^ (r + 1)
    have hrem_lt : rem < p ^ (r + 1) := Nat.mod_lt m (pow_pos hp _)
    have hm_eq : m = p ^ (r + 1) * (m / p ^ (r + 1)) + rem := (Nat.div_add_mod m (p ^ (r + 1))).symm
    have hdiv_eq : m / p ^ r = p * (m / p ^ (r + 1)) + rem / p ^ r := by
      conv_lhs => rw [hm_eq, pow_succ, mul_assoc, mul_comm (p ^ r) p, ← mul_assoc, mul_assoc (p ^ r)]
      rw [Nat.mul_add_div (pow_pos hp r), pow_succ']
    have hmod_eq : m / p ^ r % p = rem / p ^ r := by
      rw [hdiv_eq, Nat.mul_add_mod]
      refine Nat.mod_eq_of_lt ?_
      rw [Nat.div_lt_iff_lt_mul (pow_pos hp r), mul_comm, ← pow_succ]
      exact hrem_lt
    rw [hmod_eq] at hle
    have hmul : p ^ r * p ≤ p ^ r * (2 * (rem / p ^ r)) := Nat.mul_le_mul_left (p ^ r) hle
    have hdiv_le : p ^ r * (rem / p ^ r) ≤ rem := Nat.mul_div_le rem (p ^ r)
    rw [pow_succ]
    linarith

end W66P_Erdos396_R1H2R1H2R2H2R2H1R2H2R1H2R1H2R1H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R1_H2_R1_H2_R1.H1 :=
  W66P_Erdos396_R1H2R1H2R2H2R2H1R2H2R1H2R1H2R1H1.sol
