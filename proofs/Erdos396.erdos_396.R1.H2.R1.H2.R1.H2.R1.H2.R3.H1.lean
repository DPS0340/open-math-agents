import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R3
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R1.H2.R3.H1

Credit: @DPS0340
-/

namespace W68P_Erdos396_R1H2R1H2R1H2R1H2R3H1

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R3.H1 := by
  intro p n r hp hr hd
  have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
  have hdiv1 : n / p ^ r = p * (n / p ^ (r + 1)) + (n / p ^ r) % p := by
    have h1 : n / p ^ r / p = n / p ^ (r + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    rw [← h1]
    exact (Nat.div_add_mod (n / p ^ r) p).symm
  have hdiv2 : n = p ^ (r + 1) * (n / p ^ (r + 1)) + (p ^ r * ((n / p ^ r) % p) + n % p ^ r) := by
    have h0 : n = p ^ r * (n / p ^ r) + n % p ^ r := (Nat.div_add_mod n (p ^ r)).symm
    rw [hdiv1] at h0
    conv_lhs => rw [h0]
    rw [pow_succ]
    ring
  have hlt : p ^ r * ((n / p ^ r) % p) + n % p ^ r < p ^ (r + 1) := by
    have hm1 : (n / p ^ r) % p + 1 ≤ p := Nat.mod_lt _ hp.pos
    have hm2 : n % p ^ r < p ^ r := Nat.mod_lt n hpr_pos
    have hmul : p ^ r * ((n / p ^ r) % p) + p ^ r ≤ p ^ (r + 1) := by
      calc p ^ r * ((n / p ^ r) % p) + p ^ r = p ^ r * ((n / p ^ r) % p + 1) := by ring
        _ ≤ p ^ r * p := Nat.mul_le_mul_left _ hm1
        _ = p ^ (r + 1) := (pow_succ p r).symm
    omega
  have hmod_eq : n % p ^ (r + 1) = p ^ r * ((n / p ^ r) % p) + n % p ^ r := by
    conv_lhs => rw [hdiv2]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hcarry : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
    have h1 : p ^ (r + 1) ≤ p ^ r * (2 * ((n / p ^ r) % p)) := by
      rw [pow_succ]
      exact Nat.mul_le_mul_left _ hd
    have h2 : p ^ r * ((n / p ^ r) % p) ≤ n % p ^ (r + 1) := by
      rw [hmod_eq]; exact Nat.le_add_right _ _
    linarith
  have hpow_le : p ^ (r + 1) ≤ n + n := by
    have := Nat.mod_le n (p ^ (r + 1))
    omega
  refine ⟨r + 1, Finset.mem_Ico.mpr ⟨by omega, Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt hpow_le)⟩, by omega⟩

end W68P_Erdos396_R1H2R1H2R1H2R1H2R3H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R3.H1 :=
  W68P_Erdos396_R1H2R1H2R1H2R1H2R3H1.sol
