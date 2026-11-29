import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3_H3_R1.H1 := by
  intro p n j hp
  set m := p ^ j
  have hm : 0 < m := pow_pos hp j
  have hdm : m * (n / m) + n % m = n := Nat.div_add_mod n m
  have hmod : n % m < m := Nat.mod_lt n hm
  split_ifs with h
  · have h2n : 2 * n = m * (2 * (n / m) + 1) + (2 * (n % m) - m) := by
      have hm1 : m * (2 * (n / m) + 1) = 2 * (m * (n / m)) + m := by ring
      omega
    have hlt : 2 * (n % m) - m < m := by omega
    have hdiv : (2 * n) / m = 2 * (n / m) + 1 := by
      rw [h2n, Nat.mul_add_div hm, Nat.div_eq_of_lt hlt, add_zero]
    omega
  · have h2n : 2 * n = m * (2 * (n / m)) + 2 * (n % m) := by
      have hm1 : m * (2 * (n / m)) = 2 * (m * (n / m)) := by ring
      omega
    have hlt : 2 * (n % m) < m := by omega
    have hdiv : (2 * n) / m = 2 * (n / m) := by
      rw [h2n, Nat.mul_add_div hm, Nat.div_eq_of_lt hlt, add_zero]
    omega
