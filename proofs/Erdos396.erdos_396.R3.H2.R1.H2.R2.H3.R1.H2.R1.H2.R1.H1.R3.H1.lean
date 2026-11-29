import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R3
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R3.H1

Credit: @DPS0340
-/

namespace W81P_Erdos396_R3H2R1H2R2H3R1H2R1H2R1H1R3H1

theorem sol : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R3.H1 := by
  intro n p r hp hd
  refine ⟨r + 1, by omega, ?_⟩
  have hpos : 0 < p ^ r := pow_pos hp.pos r
  have h1 : n = p ^ (r + 1) * (n / p ^ (r + 1)) + n % p ^ (r + 1) := (Nat.div_add_mod n (p ^ (r + 1))).symm
  have h2 : n / p ^ r = p * (n / p ^ (r + 1)) + n % p ^ (r + 1) / p ^ r := by
    conv_lhs => rw [h1, pow_succ, mul_assoc, mul_comm (p ^ r) p, ← mul_assoc, mul_assoc (p ^ r)]
    rw [Nat.mul_add_div hpos, pow_succ']
  have hd_eq : (n / p ^ r) % p = (n % p ^ (r + 1)) / p ^ r := by
    rw [h2, Nat.mul_add_mod]
    refine Nat.mod_eq_of_lt ?_
    rw [Nat.div_lt_iff_lt_mul hpos, mul_comm, ← pow_succ]
    exact Nat.mod_lt n (pow_pos hp.pos (r + 1))
  rw [hd_eq] at hd
  have hmul : p * p ^ r ≤ 2 * ((n % p ^ (r + 1)) / p ^ r) * p ^ r := Nat.mul_le_mul_right (p ^ r) hd
  have hdiv : ((n % p ^ (r + 1)) / p ^ r) * p ^ r ≤ n % p ^ (r + 1) := Nat.div_mul_le_self _ _
  calc p ^ (r + 1) = p * p ^ r := pow_succ' p r
    _ ≤ 2 * ((n % p ^ (r + 1)) / p ^ r) * p ^ r := hmul
    _ = 2 * (((n % p ^ (r + 1)) / p ^ r) * p ^ r) := by ring
    _ ≤ 2 * (n % p ^ (r + 1)) := Nat.mul_le_mul_left 2 hdiv

end W81P_Erdos396_R3H2R1H2R2H3R1H2R1H2R1H1R3H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R3.H1 :=
  W81P_Erdos396_R3H2R1H2R2H3R1H2R1H2R1H1R3H1.sol
