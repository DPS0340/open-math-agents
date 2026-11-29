import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R1_H1_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R2.H2.R1.H1.R1.H1

Credit: @DPS0340
-/

namespace W17P_Erdos396_R1H2R1H2R2H2R2H1R2H2R1H1R1H1

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R1_H1_R1.H1 := by
  intro m p j hp hj hle
  have hmod_le : m % p ^ j ≤ m := Nat.mod_le m (p ^ j)
  have hpow_le : p ^ j ≤ 2 * m := le_trans hle (by omega)
  have hj_lt : j < 2 * m + 1 := by
    have h1 : j < p ^ j := Nat.lt_pow_self hp.one_lt
    omega
  have h1 : 1 ≤ m.centralBinom.factorization p := by
    conv_rhs =>
      rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
        Nat.factorization_choose' (b := 2 * m + 1) hp (by have := Nat.log_le_self p (m + m); omega)]
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hj, hj_lt⟩, by omega⟩⟩
  exact (hp.dvd_iff_one_le_factorization (Nat.centralBinom_pos m).ne').mpr h1

end W17P_Erdos396_R1H2R1H2R2H2R2H1R2H2R1H1R1H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R1_H1_R1.H1 :=
  W17P_Erdos396_R1H2R1H2R2H2R2H1R2H2R1H1R1H1.sol
