import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R1_H2_R2.H1 := by
  rintro p n hp ⟨r, hr⟩
  refine ⟨r + 1, by omega, ?_⟩
  set q := n / p ^ r
  set a := q / p
  set b := q % p
  set c := n % p ^ r
  have hppos : 0 < p ^ r := pow_pos hp.pos r
  have hq : p * a + b = q := Nat.div_add_mod q p
  have hn : p ^ r * q + c = n := Nat.div_add_mod n (p ^ r)
  have hc : c < p ^ r := Nat.mod_lt n hppos
  have hb : b < p := Nat.mod_lt q hp.pos
  have hrem_lt : p ^ r * b + c < p ^ (r + 1) := by
    rw [pow_succ]
    have h1 : p ^ r * (b + 1) ≤ p ^ r * p := Nat.mul_le_mul_left _ hb
    linarith
  have hn_eq : n = p ^ (r + 1) * a + (p ^ r * b + c) := by
    rw [pow_succ]
    nlinarith
  have hmod : n % p ^ (r + 1) = p ^ r * b + c := by
    rw [hn_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  rw [hmod, pow_succ]
  have hmul : p ^ r * p ≤ p ^ r * (2 * b) := Nat.mul_le_mul_left _ hr
  nlinarith
