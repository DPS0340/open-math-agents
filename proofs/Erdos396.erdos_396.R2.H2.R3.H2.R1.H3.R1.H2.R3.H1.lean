import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R3
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R1.H2.R3.H1

Credit: @DPS0340
-/

namespace W68P_Erdos396_R2H2R3H2R1H3R1H2R3H1

theorem sol : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R3.H1 := by
  intro p q i r hp hd
  have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
  have hdiv1 : q / p ^ r = p * (q / p ^ (r + 1)) + (q / p ^ r) % p := by
    have h1 : q / p ^ r / p = q / p ^ (r + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    rw [← h1]
    exact (Nat.div_add_mod (q / p ^ r) p).symm
  have hdiv2 : q = p ^ (r + 1) * (q / p ^ (r + 1)) + (p ^ r * ((q / p ^ r) % p) + q % p ^ r) := by
    have h0 : q = p ^ r * (q / p ^ r) + q % p ^ r := (Nat.div_add_mod q (p ^ r)).symm
    rw [hdiv1] at h0
    conv_lhs => rw [h0]
    rw [pow_succ]
    ring
  have hlt : p ^ r * ((q / p ^ r) % p) + q % p ^ r < p ^ (r + 1) := by
    have hm1 : (q / p ^ r) % p + 1 ≤ p := Nat.mod_lt _ hp.pos
    have hm2 : q % p ^ r < p ^ r := Nat.mod_lt q hpr_pos
    have hmul : p ^ r * ((q / p ^ r) % p) + p ^ r ≤ p ^ (r + 1) := by
      calc p ^ r * ((q / p ^ r) % p) + p ^ r = p ^ r * ((q / p ^ r) % p + 1) := by ring
        _ ≤ p ^ r * p := Nat.mul_le_mul_left _ hm1
        _ = p ^ (r + 1) := (pow_succ p r).symm
    omega
  have hmod_eq : q % p ^ (r + 1) = p ^ r * ((q / p ^ r) % p) + q % p ^ r := by
    conv_lhs => rw [hdiv2]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hcarry : p ^ (r + 1) ≤ 2 * (q % p ^ (r + 1)) := by
    have h1 : p ^ (r + 1) ≤ p ^ r * (2 * ((q / p ^ r) % p)) := by
      rw [pow_succ]
      exact Nat.mul_le_mul_left _ hd
    have h2 : p ^ r * ((q / p ^ r) % p) ≤ q % p ^ (r + 1) := by
      rw [hmod_eq]; exact Nat.le_add_right _ _
    linarith
  have hmul : p ^ (r + 2) ≤ p * (2 * (q % p ^ (r + 1))) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left p hcarry
  linarith

end W68P_Erdos396_R2H2R3H2R1H3R1H2R3H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R3.H1 :=
  W68P_Erdos396_R2H2R3H2R1H3R1H2R3H1.sol
