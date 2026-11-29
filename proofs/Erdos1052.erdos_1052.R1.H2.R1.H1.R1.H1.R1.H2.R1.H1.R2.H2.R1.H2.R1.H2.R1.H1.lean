import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1
import Mathlib

open scoped BigOperators

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro m Q hm128 hm8 hQ bal q hqQ
  obtain ⟨hqp, hq2, hq3, hqnot⟩ := hQ q hqQ
  have hq19 : q ≠ 19 := fun he => hqnot (by subst he; simp)
  have hq257 : q ≠ 257 := fun he => hqnot (by subst he; simp)
  have hp19 : Nat.Prime 19 := by norm_num
  have hp257 : Nat.Prime 257 := by norm_num
  have hnot_c : ¬ q ∣ 2 ^ (m + 1) * 1186569 := by
    intro hd
    rcases hqp.dvd_mul.mp hd with hd2 | hdk
    · exact hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow hd2))
    · have hk_eq : (1186569 : ℕ) = 3 ^ 5 * (19 * 257) := by norm_num
      rw [hk_eq] at hdk
      rcases hqp.dvd_mul.mp hdk with hd3 | hd19257
      · exact hq3 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_three).mp (hqp.dvd_of_dvd_pow hd3))
      · rcases hqp.dvd_mul.mp hd19257 with hd19 | hd257
        · exact hq19 ((Nat.prime_dvd_prime_iff_eq hqp hp19).mp hd19)
        · exact hq257 ((Nat.prime_dvd_prime_iff_eq hqp hp257).mp hd257)
  have hnot_2097152 : ¬ q ∣ 2097152 := by
    have h21 : (2097152 : ℕ) = 2 ^ 21 := by norm_num
    rw [h21]
    exact fun hd => hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow hd))
  have hsqf : Squarefree (∏ p ∈ Q, p) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ (fun p hp => (hQ p hp).1.squarefree)
    intro p hp r hr hpr
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hQ p hp).1 (hQ r hr).1).mpr hpr)
  have hnot_qq : ¬ q * q ∣ (2 ^ m + 1) * 2097152 * ∏ r ∈ Q, (r + 1) := by
    intro hqq
    rw [bal] at hqq
    have hcop_q : q.Coprime (2 ^ (m + 1) * 1186569) := hqp.coprime_iff_not_dvd.mpr hnot_c
    have hqq_prod : q * q ∣ ∏ r ∈ Q, r := (hcop_q.mul_left hcop_q).dvd_of_dvd_mul_left hqq
    exact hqp.ne_one (Nat.isUnit_iff.mp (hsqf q hqq_prod))
  have hq_lhs : q ∣ (2 ^ m + 1) * 2097152 * ∏ r ∈ Q, (r + 1) := by
    rw [bal]
    exact (Finset.dvd_prod_of_mem (fun r : ℕ => r) hqQ).mul_left _
  constructor
  · constructor
    · intro hq_seed q' hq'Q hq_shift
      have hprod_shift : q ∣ ∏ r ∈ Q, (r + 1) :=
        hq_shift.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r + 1) hq'Q)
      exact hnot_qq (mul_dvd_mul (hq_seed.mul_right 2097152) hprod_shift)
    · intro hno_shift
      rcases hqp.dvd_mul.mp hq_lhs with hleft | hright
      · rcases hqp.dvd_mul.mp hleft with hseed | hpow2
        · exact hseed
        · exact (hnot_2097152 hpow2).elim
      · obtain ⟨q', hq'Q, hdiv⟩ := (hqp.prime.dvd_finsetProd_iff _).mp hright
        exact (hno_shift q' hq'Q hdiv).elim
  · intro hq_seed
    have : Fact q.Prime := ⟨hqp⟩
    have h2ne0 : (2 : ZMod q) ≠ 0 := by
      intro h0
      have hzd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hzd)
    have hpow_neg1 : (2 : ZMod q) ^ m = -1 := by
      have hz0 : ((2 ^ m + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hq_seed
      push_cast at hz0
      exact eq_neg_of_add_eq_zero_left hz0
    have hpow_2m : (2 : ZMod q) ^ (2 * m) = 1 := by
      rw [mul_comm 2 m, pow_mul, hpow_neg1]
      ring
    have hpow_m_ne1 : (2 : ZMod q) ^ m ≠ 1 := by
      rw [hpow_neg1]
      intro hneg1_eq1
      have h2_0 : (2 : ZMod q) = 0 := by linear_combination -hneg1_eq1
      exact h2ne0 h2_0
    have hord_dvd_2m : orderOf (2 : ZMod q) ∣ 2 * m := orderOf_dvd_iff_pow_eq_one.mpr hpow_2m
    have hord_ndvd_m : ¬ orderOf (2 : ZMod q) ∣ m :=
      fun hd => hpow_m_ne1 (orderOf_dvd_iff_pow_eq_one.mp hd)
    set u := 2 * (m / 16) + 1
    have hm_eq : m = 8 * u := by dsimp [u]; omega
    have h2m_eq : 2 * m = 16 * u := by omega
    have h16_dvd_ord : 16 ∣ orderOf (2 : ZMod q) := by
      by_contra hnot16
      have hv2_lt : (orderOf (2 : ZMod q)).factorization 2 < 4 := by
        by_contra hge4
        have h16 : 2 ^ 4 ∣ orderOf (2 : ZMod q) :=
          (Nat.pow_dvd_pow 2 (by omega : 4 ≤ (orderOf (2 : ZMod q)).factorization 2)).trans
            (Nat.ordProj_dvd _ 2)
        exact hnot16 (by norm_num at h16; exact h16)
      have hord_pos : 0 < orderOf (2 : ZMod q) :=
        Nat.pos_of_dvd_of_pos hord_dvd_2m (by omega)
      have h2part_dvd8 : 2 ^ (orderOf (2 : ZMod q)).factorization 2 ∣ 8 := by
        have hle3 : (orderOf (2 : ZMod q)).factorization 2 ≤ 3 := by omega
        exact (Nat.pow_dvd_pow 2 hle3).trans (by norm_num : 2 ^ 3 ∣ 8)
      have hodd_part_dvd_u : ordCompl[2] (orderOf (2 : ZMod q)) ∣ u := by
        have hd1 : ordCompl[2] (orderOf (2 : ZMod q)) ∣ 16 * u :=
          (Nat.ordCompl_dvd _ 2).trans (h2m_eq ▸ hord_dvd_2m)
        have hcop16 : (ordCompl[2] (orderOf (2 : ZMod q))).Coprime 16 := by
          have h2nd : ¬ 2 ∣ ordCompl[2] (orderOf (2 : ZMod q)) :=
            Nat.not_dvd_ordCompl Nat.prime_two hord_pos.ne'
          exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2nd).symm.pow_right 4
        exact hcop16.dvd_of_dvd_mul_left hd1
      have hprod_dvd : 2 ^ (orderOf (2 : ZMod q)).factorization 2 * ordCompl[2] (orderOf (2 : ZMod q)) ∣ 8 * u :=
        mul_dvd_mul h2part_dvd8 hodd_part_dvd_u
      rw [Nat.ordProj_mul_ordCompl_eq_self] at hprod_dvd
      exact hord_ndvd_m (hm_eq.symm ▸ hprod_dvd)
    have hord_dvd_q1 : orderOf (2 : ZMod q) ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
    have h16_dvd_q1 : 16 ∣ q - 1 := h16_dvd_ord.trans hord_dvd_q1
    have hq_gt2 : 2 < q := lt_of_le_of_ne hqp.two_le hq2.symm
    omega
