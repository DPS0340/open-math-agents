import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2_H1_R2.H1 := by
  intro a p r ha heven hp hr hp4 hr4 h2p hsub
  set v := a.factorization 2
  set m := a / 2 ^ v
  have ha0 : a ≠ 0 := by omega
  have ham : 2 ^ v * m = a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have hm_odd : Odd m := by
    have hnd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two ha0
    exact Nat.odd_iff.mpr (by omega)
  have hpart1 : 2 ^ (2 ^ v) + 1 ∣ 2 ^ a + 1 := by
    have h := hm_odd.nat_add_dvd_pow_add_pow (2 ^ (2 ^ v)) 1
    rw [one_pow, ← pow_mul, ham] at h
    exact h
  set t := (r + 1) / (2 * p)
  have ht_eq : 2 * p * t = r + 1 := Nat.mul_div_cancel' h2p
  have hpart2 : Odd t := by
    by_contra hnot
    have hev : Even t := Nat.not_odd_iff_even.mp hnot
    obtain ⟨u, hu⟩ := hev
    have h4 : 4 ∣ r + 1 := ⟨p * u, by rw [← ht_eq, hu]; ring⟩
    omega
  have hpart3 : 2 ^ min ((1 + p).factorization 2) v ∣ t + 1 := by
    set k := min ((1 + p).factorization 2) v
    have hkv : k ≤ v := min_le_right _ _
    have hkp : k ≤ (1 + p).factorization 2 := min_le_left _ _
    have hd1 : 2 ^ (k + 1) ∣ r - 1 := (Nat.pow_dvd_pow 2 (by omega : k + 1 ≤ v + 1)).trans hsub
    have hd2 : 2 ^ k ∣ 1 + p := (Nat.pow_dvd_pow 2 hkp).trans (Nat.ordProj_dvd (1 + p) 2)
    have hd2' : 2 ^ (k + 1) ∣ 2 * (1 + p) := by
      rw [pow_succ, mul_comm (2 ^ k) 2]
      exact mul_dvd_mul_left 2 hd2
    have hsum : 2 ^ (k + 1) ∣ (r - 1) + 2 * (1 + p) := dvd_add hd1 hd2'
    have hid : (r - 1) + 2 * (1 + p) = 2 * (p * (t + 1)) := by
      have hr1 : 1 ≤ r := hr.one_le
      have hexp : 2 * (p * (t + 1)) = 2 * p * t + 2 * p := by ring
      omega
    rw [hid, pow_succ, mul_comm (2 ^ k) 2] at hsum
    have hcancel : 2 ^ k ∣ p * (t + 1) := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hsum
    have hcop : Nat.Coprime (2 ^ k) p := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))).pow_left k
    exact hcop.dvd_of_dvd_mul_left hcancel
  exact ⟨hpart1, hpart2, hpart3⟩

