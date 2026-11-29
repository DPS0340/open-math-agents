import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R3
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H2.R1.H2.R3.H1

Credit: @DPS0340
-/

namespace W43P_Erdos396_R3H2R2H2R1H2R3H2R1H2R3H1

theorem sol : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R3.H1 := by
  intro n i p hp hin hip hdiv
  set m := n - i
  have hnm : n = m + i := (Nat.sub_add_cancel (le_of_lt hin)).symm
  have hm_pos : 0 < m := Nat.sub_pos_of_lt hin
  have hmod_add : ∀ j : ℕ, 1 ≤ j → n % p ^ j = m % p ^ j + i := by
    intro j hj
    have hp_dvd_pj : p ∣ p ^ j := dvd_pow_self p (by omega)
    have hp_dvd_mod : p ∣ m % p ^ j := (Nat.dvd_mod_iff hp_dvd_pj).mpr hdiv
    obtain ⟨q, hq⟩ := hp_dvd_mod
    have hpj_eq : p ^ j = p * p ^ (j - 1) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
    have hlt_mod : m % p ^ j < p ^ j := Nat.mod_lt m (pow_pos hp.pos j)
    have hq_lt : q < p ^ (j - 1) := by
      rw [hq, hpj_eq] at hlt_mod
      exact Nat.lt_of_mul_lt_mul_left hlt_mod
    have hsum_lt : m % p ^ j + i < p ^ j := by
      have : p * (q + 1) ≤ p * p ^ (j - 1) := Nat.mul_le_mul_left p hq_lt
      rw [mul_add, mul_one, ← hq, ← hpj_eq] at this
      omega
    rw [hnm, Nat.add_mod, Nat.mod_eq_of_lt (lt_of_lt_of_le hip (by rw [hpj_eq]; exact Nat.le_mul_of_pos_right p (pow_pos hp.pos _)))]
    exact Nat.mod_eq_of_lt hsum_lt
  constructor
  · intro h2i
    apply congrArg Finset.card
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hiff : ∀ (hj : 1 ≤ j), p ^ j ≤ 2 * (m % p ^ j) ↔ p ^ j ≤ 2 * (n % p ^ j) := by
      intro hj
      rw [hmod_add j hj]
      constructor
      · intro h; omega
      · intro h
        by_contra hlt
        have hp_dvd_pj : p ∣ p ^ j := dvd_pow_self p (by omega)
        obtain ⟨q, hq⟩ := (Nat.dvd_mod_iff hp_dvd_pj).mpr hdiv
        have hpj_eq : p ^ j = p * p ^ (j - 1) := by
          conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
        have h2q : 2 * q < p ^ (j - 1) := by
          have : p * (2 * q) < p * p ^ (j - 1) := by
            rw [← hpj_eq]; have : p * (2 * q) = 2 * (m % p ^ j) := by rw [hq]; ring
            omega
          exact Nat.lt_of_mul_lt_mul_left this
        have hle_p : p * (2 * q + 1) ≤ p * p ^ (j - 1) := Nat.mul_le_mul_left p h2q
        have : 2 * (m % p ^ j) + p ≤ p ^ j := by
          rw [hpj_eq]
          have : p * (2 * q + 1) = 2 * (m % p ^ j) + p := by rw [hq]; ring
          omega
        omega
    constructor
    · rintro ⟨⟨hj1, hjlog⟩, hcarry⟩
      exact ⟨⟨hj1, hjlog.trans (Nat.log_mono_right (by omega))⟩, (hiff hj1).mp hcarry⟩
    · rintro ⟨⟨hj1, _⟩, hcarry⟩
      have hcm := (hiff hj1).mpr hcarry
      have hpow_le : p ^ j ≤ 2 * m := hcm.trans (Nat.mul_le_mul_left 2 (Nat.mod_le m _))
      exact ⟨⟨hj1, Nat.le_log_of_pow_le hp.one_lt hpow_le⟩, hcm⟩
  · intro hp2i hnsq
    have hpad_le : padicValNat p m ≤ 1 := by
      rw [← Nat.factorization_def m hp]
      by_contra hgt
      have h2 : 2 ≤ m.factorization p := by omega
      exact hnsq (dvd_trans (pow_dvd_pow p h2) (Nat.ordProj_dvd m p))
    have hmem1 : 1 ∈ (Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hmod1 : n % p ^ 1 = i := by
        rw [hmod_add 1 le_rfl, pow_one, Nat.mod_eq_zero_of_dvd hdiv, zero_add]
      have hpow_le : p ^ 1 ≤ 2 * n := by
        rw [pow_one]
        have : i ≤ n := le_of_lt hin
        omega
      exact ⟨⟨le_rfl, Nat.le_log_of_pow_le hp.one_lt hpow_le⟩, by rw [hmod1, pow_one]; exact hp2i⟩
    have hpos : 1 ≤ ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card :=
      Finset.card_pos.mpr ⟨1, hmem1⟩
    omega

end W43P_Erdos396_R3H2R2H2R1H2R3H2R1H2R3H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R3.H1 :=
  W43P_Erdos396_R3H2R2H2R1H2R3H2R1H2R3H1.sol
