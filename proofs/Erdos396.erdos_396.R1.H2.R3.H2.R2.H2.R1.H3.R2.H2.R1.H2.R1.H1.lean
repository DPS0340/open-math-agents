import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1.H3.R2.H2.R1.H2.R1.H1

Credit: @DPS0340
-/

namespace W18P_Erdos396_R1H2R3H2R2H2R1H3R2H2R1H2R1H1

open Finset

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R1_H2_R1.H1 := by
  intro n p L i hp hin hiL hdvd
  have hv_lt : padicValNat p (n - i) ≤ L := by
    by_contra hgt
    have hL_le : L ≤ (n - i).factorization p := by
      rw [Nat.factorization_def _ hp]; omega
    have hni_dvd : p ^ L ∣ n - i :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mpr hL_le
    have hsum : (n - i) + (i + 1) = n + 1 := by omega
    rw [← hsum] at hdvd
    have hi_dvd : p ^ L ∣ i + 1 := (Nat.dvd_add_iff_right hni_dvd).mpr hdvd
    have hle := Nat.le_of_dvd (by omega : 0 < i + 1) hi_dvd
    omega
  have hsub : Finset.Icc 1 L ⊆
      (Finset.Ico 1 (Nat.log p n + 2)).filter
        (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)) := by
    intro j hj
    obtain ⟨hj1, hjL⟩ := Finset.mem_Icc.mp hj
    obtain ⟨m, hm⟩ := dvd_trans (Nat.pow_dvd_pow p hjL) hdvd
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simp at hm
      · exact hpos
    have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
    have hpj1_pos : 0 < p ^ (j - 1) := pow_pos hp.pos (j - 1)
    have hpj_eq : p ^ j = p ^ (j - 1) * p := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
    have hpj_le_n1 : p ^ j ≤ n + 1 := by
      have : p ^ j * 1 ≤ p ^ j * m := Nat.mul_le_mul_left _ hm_pos
      omega
    have hpj1_le_n : p ^ (j - 1) ≤ n := by
      have h2 : p ^ (j - 1) * 2 ≤ p ^ (j - 1) * p := Nat.mul_le_mul_left _ hp.two_le
      omega
    have hj_log : j - 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt hpj1_le_n
    have hn_eq : n = p ^ (j - 1) * (p * m - 1) + (p ^ (j - 1) - 1) := by
      have h1 : p ^ (j - 1) * (p * m - 1) + p ^ (j - 1) = p ^ j * m := by
        rw [hpj_eq]
        have hpm : 1 ≤ p * m := by nlinarith [hp.two_le]
        zify [hpm]; ring
      omega
    have hdiv_eq : n / p ^ (j - 1) = p * m - 1 := by
      rw [hn_eq, Nat.mul_add_div hpj1_pos, Nat.div_eq_of_lt (by omega : p ^ (j - 1) - 1 < p ^ (j - 1)), add_zero]
    have hmod_eq : (p * m - 1) % p = p - 1 := by
      have heq : p * m - 1 = (p - 1) + p * (m - 1) := by
        have : p * m = p * (m - 1) + p := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega]
          ring
        have := hp.two_le; omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := hp.two_le; omega)]
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, by omega⟩, ?_⟩
    rw [hdiv_eq, hmod_eq]
    have := hp.two_le; omega
  calc padicValNat p (n - i) ≤ L := hv_lt
    _ = (Finset.Icc 1 L).card := by simp
    _ ≤ ((Finset.Ico 1 (Nat.log p n + 2)).filter
          (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card :=
        Finset.card_le_card hsub

end W18P_Erdos396_R1H2R3H2R2H2R1H3R2H2R1H2R1H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R1_H2_R1.H1 :=
  W18P_Erdos396_R1H2R3H2R2H2R1H3R2H2R1H2R1H1.sol
