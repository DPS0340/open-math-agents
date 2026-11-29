import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R3
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R3.H2.R3.H3

Credit: @DPS0340
-/

namespace W78P_Erdos396_R2H2R2H2R2H2R1H2R3H2R3H3

theorem sol : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R3.H3 := by
  intro p m r _ hd
  by_cases hp0 : p = 0
  · subst hp0; simp
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
  have hpr_pos : 0 < p ^ r := pow_pos hp_pos r
  have hdiv1 : m / p ^ r = p * (m / p ^ (r + 1)) + (m / p ^ r) % p := by
    have h1 : m / p ^ r / p = m / p ^ (r + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    rw [← h1]
    exact (Nat.div_add_mod (m / p ^ r) p).symm
  have hdiv2 : m = p ^ (r + 1) * (m / p ^ (r + 1)) + (p ^ r * ((m / p ^ r) % p) + m % p ^ r) := by
    have h0 : m = p ^ r * (m / p ^ r) + m % p ^ r := (Nat.div_add_mod m (p ^ r)).symm
    rw [hdiv1] at h0
    conv_lhs => rw [h0]
    rw [pow_succ]
    ring
  have hlt : p ^ r * ((m / p ^ r) % p) + m % p ^ r < p ^ (r + 1) := by
    have hm1 : (m / p ^ r) % p + 1 ≤ p := Nat.mod_lt _ hp_pos
    have hm2 : m % p ^ r < p ^ r := Nat.mod_lt m hpr_pos
    have hmul : p ^ r * ((m / p ^ r) % p) + p ^ r ≤ p ^ (r + 1) := by
      calc p ^ r * ((m / p ^ r) % p) + p ^ r = p ^ r * ((m / p ^ r) % p + 1) := by ring
        _ ≤ p ^ r * p := Nat.mul_le_mul_left _ hm1
        _ = p ^ (r + 1) := (pow_succ p r).symm
    omega
  have hmod_eq : m % p ^ (r + 1) = p ^ r * ((m / p ^ r) % p) + m % p ^ r := by
    conv_lhs => rw [hdiv2]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have h1 : p ^ (r + 1) ≤ p ^ r * (2 * ((m / p ^ r) % p)) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ hd
  have h2 : p ^ r * ((m / p ^ r) % p) ≤ m % p ^ (r + 1) := by
    rw [hmod_eq]; exact Nat.le_add_right _ _
  linarith

end W78P_Erdos396_R2H2R2H2R2H2R1H2R3H2R3H3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R3.H3 :=
  W78P_Erdos396_R2H2R2H2R2H2R1H2R3H2R3H3.sol
