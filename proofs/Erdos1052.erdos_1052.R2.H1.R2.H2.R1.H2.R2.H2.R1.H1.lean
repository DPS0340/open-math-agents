import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2_H2_R1
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.OrderOfElement

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2_H2_R1.H1 := by
  intro p k q r hp _hp2 hq hqp hk hne hd2r hndr
  have hr_pos : 0 < r := Nat.pos_of_ne_zero (fun hr0 => hndr (by simp [hr0]))
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hcop : Nat.Coprime q (p ^ k) := ((Nat.coprime_primes hq hp).mpr hqp).pow_right k
  let u : (ZMod (p ^ k))ˣ := ZMod.unitOfCoprime q hcop
  have hu_ord : orderOf (q : ZMod (p ^ k)) = orderOf u := by
    have hval : (u : ZMod (p ^ k)) = (q : ZMod (p ^ k)) := ZMod.coe_unitOfCoprime q hcop
    rw [← hval, orderOf_units]
  have hd_tot : orderOf (q : ZMod (p ^ k)) ∣ p ^ (k - 1) * (p - 1) := by
    rw [hu_ord, ← Nat.totient_prime_pow hp (by omega : 0 < k), ← ZMod.card_units_eq_totient]
    exact orderOf_dvd_card
  set d := orderOf (q : ZMod (p ^ k))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd_split : 2 ^ d.factorization 2 * ordCompl[2] d = d := Nat.ordProj_mul_ordCompl_eq_self d 2
  have hr_split : 2 ^ r.factorization 2 * ordCompl[2] r = r := Nat.ordProj_mul_ordCompl_eq_self r 2
  have hnot2_od : ¬ 2 ∣ ordCompl[2] d := Nat.not_dvd_ordCompl Nat.prime_two hne
  have hcop_od2 : Nat.Coprime (ordCompl[2] d) 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2_od).symm
  have hod_dvd_r : ordCompl[2] d ∣ r :=
    hcop_od2.dvd_of_dvd_mul_left ((Nat.ordCompl_dvd d 2).trans hd2r)
  have hod_dvd_or : ordCompl[2] d ∣ ordCompl[2] r :=
    (hcop_od2.pow_right _).dvd_of_dvd_mul_left (hr_split.symm ▸ hod_dvd_r)
  have hv_le : padicValNat 2 d ≤ padicValNat 2 r + 1 := by
    have hdv2 : 2 ^ padicValNat 2 d ∣ 2 * r := pow_padicValNat_dvd.trans hd2r
    have hle := (padicValNat_dvd_iff_le (by omega : 2 * r ≠ 0)).mp hdv2
    rw [padicValNat.mul (by decide : 2 ≠ 0) hr_pos.ne', padicValNat.self one_lt_two] at hle
    omega
  have hv_not_le : ¬ padicValNat 2 d ≤ padicValNat 2 r := by
    intro hle
    apply hndr
    have hfac_d : d.factorization 2 = padicValNat 2 d := Nat.factorization_def d Nat.prime_two
    have hfac_r : r.factorization 2 = padicValNat 2 r := Nat.factorization_def r Nat.prime_two
    have hpow : 2 ^ d.factorization 2 ∣ 2 ^ r.factorization 2 :=
      Nat.pow_dvd_pow 2 (by omega)
    rw [← hd_split, ← hr_split]
    exact mul_dvd_mul hpow hod_dvd_or
  exact ⟨hr_pos, hd_tot, by omega, hod_dvd_or⟩
