import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R2_H3_R2
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R2.H2.R3.H2.R2.H3.R2.H3.R2.H1

Credit: @DPS0340
-/

namespace W79P_Erdos396_R2H2R3H2R2H3R2H3R2H1

theorem sol : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R2_H3_R2.H1 := by
  intro n p i r hp hip hin hdvd
  have hmod : n % p = i := by
    obtain ⟨k, hk⟩ := hdvd
    have hn : n = p * k + i := by omega
    rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt hip]
  have hdiv : (n - i) / p = n / p := by
    have := Nat.div_add_mod n p
    have hsub : n - i = p * (n / p) := by omega
    rw [hsub, Nat.mul_div_right _ hp.pos]
  rw [hdiv, Nat.div_div_eq_div_mul, pow_succ']

end W79P_Erdos396_R2H2R3H2R2H3R2H3R2H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R2_H3_R2.H1 :=
  W79P_Erdos396_R2H2R3H2R2H3R2H3R2H1.sol
