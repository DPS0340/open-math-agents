import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R3.H1

Credit: @DPS0340
-/

namespace W14P_R2H2R2H2R2H2R2H2R3H1

theorem sol : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3.H1 := by
  intro n p k hp hkp hkn hdvd
  rw [Nat.descFactorial_eq_prod_range] at hdvd
  obtain ⟨i, hi, hidvd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hdvd
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  obtain ⟨q, hq⟩ := hidvd
  have hn : n = p * q + i := by omega
  rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : i < p)]
  exact hik

end W14P_R2H2R2H2R2H2R2H2R3H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3.H1 :=
  W14P_R2H2R2H2R2H2R2H2R3H1.sol
