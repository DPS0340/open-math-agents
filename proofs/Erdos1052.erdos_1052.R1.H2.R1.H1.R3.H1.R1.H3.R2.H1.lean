import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1_H3_R2.H1 := by
  intro a z ha hz hz2 d hd0 heven hda hodd
  have : Fact z.Prime := ⟨hz⟩
  have h2ne : (2 : ZMod z) ≠ 0 := by
    intro h0
    have h2dvd := (ZMod.natCast_eq_zero_iff 2 z).mp h0
    exact hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp h2dvd)
  have hord_eq : 2 * d = orderOf (2 : ZMod z) := by
    obtain ⟨k, hk⟩ := heven; dsimp [d]; omega
  have h2d_dvd : 2 * d ∣ z - 1 := by
    rw [hord_eq]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne)
  have hz3 : 3 ≤ z := by have := hz.two_le; omega
  have h2d_le : 2 * d + 1 ≤ z := by
    have := Nat.le_of_dvd (by omega : 0 < z - 1) h2d_dvd; omega
  have hfac_eq : d.factorization 2 = a.factorization 2 := by
    have hmul : d * (a / d) = a := Nat.mul_div_cancel' hda
    have hq_ne : a / d ≠ 0 := by rintro h0; rw [h0, mul_zero] at hmul; omega
    have hq_not2 : ¬ 2 ∣ a / d := fun h2 => by obtain ⟨k, hk⟩ := hodd; omega
    rw [← hmul, Nat.factorization_mul hd0.ne' hq_ne, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hq_not2, add_zero]
  refine ⟨h2d_dvd, h2d_le, hfac_eq, ?_⟩
  have hpow_dvd : 2 ^ d.factorization 2 ∣ d := Nat.ordProj_dvd d 2
  have hpow_le : 2 ^ d.factorization 2 ≤ d := Nat.le_of_dvd hd0 hpow_dvd
  have hpow1 : 2 ^ (a.factorization 2 + 1) = 2 * 2 ^ d.factorization 2 := by
    rw [← hfac_eq, pow_succ']
  omega
