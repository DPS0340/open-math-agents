import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2
import Mathlib

-- Credit: @DPS0340

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2.H1 := by
  intro p n i hp hip hin hdvd ⟨j, hj1, hj⟩
  refine ⟨j + 1, by omega, ?_⟩
  set m := (n - i) / p
  have hpm : p * m = n - i := Nat.mul_div_cancel' hdvd
  have hn_eq : n = p * m + i := by omega
  have hpj : 0 < p ^ j := pow_pos hp.pos j
  set q' := m / p ^ j
  set rem := m % p ^ j
  have hrem_lt : rem < p ^ j := Nat.mod_lt m hpj
  have hrem1 : rem + 1 ≤ p ^ j := Nat.succ_le_of_lt hrem_lt
  have hm_eq : p ^ j * q' + rem = m := Nat.div_add_mod m (p ^ j)
  have hlt : i + p * rem < p * p ^ j := by
    calc i + p * rem < p + p * rem := Nat.add_lt_add_right hip _
    _ = p * (rem + 1) := by ring
    _ ≤ p * p ^ j := Nat.mul_le_mul_left p hrem1
  have hdecomp : n = (i + p * rem) + (p * p ^ j) * q' := by
    calc n = p * m + i := hn_eq
    _ = p * (p ^ j * q' + rem) + i := by rw [hm_eq]
    _ = (i + p * rem) + (p * p ^ j) * q' := by ring
  have hmod : n % p ^ (j + 1) = i + p * rem := by
    rw [pow_succ']
    conv_lhs => rw [hdecomp]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [hmod, pow_succ']
  have hmul : p * p ^ j ≤ p * (2 * rem) := Nat.mul_le_mul_left p hj
  calc p * p ^ j ≤ p * (2 * rem) := hmul
    _ = 2 * (p * rem) := by ring
    _ ≤ 2 * (i + p * rem) := by omega
