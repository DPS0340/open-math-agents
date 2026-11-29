import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R3.H1 := by
  intro p q r hp hp2 hdvd
  haveI : Fact p.Prime := ⟨hp⟩
  have hrpos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, pow_zero] at hdvd
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact hp.ne_one h1
    · exact hp2 h2
  have hcop : Nat.Coprime q p := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hpq
    have hpqr : p ∣ q ^ r := hpq.trans (dvd_pow_self q (by omega))
    exact hp.not_dvd_one ((Nat.dvd_add_left hpqr).mp hdvd)
  have hqz : (q : ZMod p) ≠ 0 := by
    intro h0
    have hpq : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h0
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpq dvd_rfl)
  have hferm : orderOf (q : ZMod p) ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hqz)
  have hqneg : (q : ZMod p) ^ r = -1 := by
    have hz : ((1 + q ^ r : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (1 + q ^ r) p).mpr hdvd
    push_cast at hz
    linear_combination hz
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination -h
    have hp2d : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    rcases (Nat.dvd_prime Nat.prime_two).mp hp2d with h1 | h2'
    · exact hp.ne_one h1
    · exact hp2 h2'
  have hd2 : orderOf (q : ZMod p) ∣ 2 * r := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hqneg]
    norm_num
  have hnd : ¬ orderOf (q : ZMod p) ∣ r := by
    intro hd
    have h1 : (q : ZMod p) ^ r = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    rw [hqneg] at h1
    exact hne h1
  exact ⟨hcop, hferm, hd2, hnd⟩
