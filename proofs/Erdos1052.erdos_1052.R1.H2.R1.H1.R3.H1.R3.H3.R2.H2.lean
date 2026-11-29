import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3_H3_R2.H2 := by
  intro a z ha1 hzp hz2 d hd0 ⟨hev, hda, hodd⟩
  have : Fact z.Prime := ⟨hzp⟩
  have h2dvd : 2 ∣ orderOf (2 : ZMod z) := even_iff_two_dvd.mp hev
  have h2d : 2 * d = orderOf (2 : ZMod z) := Nat.mul_div_cancel' h2dvd
  have h2ne0 : (2 : ZMod z) ≠ 0 := by
    intro h0
    have hzd2 : z ∣ 2 := (ZMod.natCast_eq_zero_iff 2 z).mp (by simpa using h0)
    exact hz2 ((Nat.prime_dvd_prime_iff_eq hzp Nat.prime_two).mp hzd2)
  have hord_dvd : orderOf (2 : ZMod z) ∣ z - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
  have h2d_dvd : 2 * d ∣ z - 1 := h2d.symm ▸ hord_dvd
  have hzgt2 : 2 < z := lt_of_le_of_ne hzp.two_le hz2.symm
  have h2d_le : 2 * d ≤ z - 1 := Nat.le_of_dvd (by omega) h2d_dvd
  have h2d1_le : 2 * d + 1 ≤ z := by omega
  have hq0 : a / d ≠ 0 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have ha_eq : d * (a / d) = a := Nat.mul_div_cancel' hda
  have hq_ndvd2 : ¬ 2 ∣ a / d := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have hv2_eq : d.factorization 2 = a.factorization 2 := by
    rw [← ha_eq, Nat.factorization_mul hd0.ne' hq0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hq_ndvd2, add_zero]
  have hpow_dvd : 2 ^ d.factorization 2 ∣ d := Nat.ordProj_dvd d 2
  have hpow_le : 2 ^ d.factorization 2 ≤ d := Nat.le_of_dvd hd0 hpow_dvd
  have hceil : 2 ^ (a.factorization 2 + 1) + 1 ≤ z := by
    rw [← hv2_eq, pow_succ']
    omega
  exact ⟨h2d_dvd, h2d1_le, hv2_eq, hceil⟩
