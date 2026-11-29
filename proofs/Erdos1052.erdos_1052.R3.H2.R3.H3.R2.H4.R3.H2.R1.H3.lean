import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R3_H2_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R3.H2.R3.H3.R2.H4.R3.H2.R1.H3

Credit: @DPS0340
-/

namespace W44P_Erdos1052_R3H2R3H3R2H4R3H2R1H3

open scoped BigOperators

private lemma euler_v2_aux : ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n → padicValNat 2 n + 1 = ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
  intro n hn_pos hprod
  have hn0 : n ≠ 0 := hn_pos.ne'
  have h2dvd : 2 ∣ n := by
    by_contra hnot2
    have hodd : ∀ p ∈ n.primeFactors, p % 2 = 1 := fun p hp => by
      rcases (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd with rfl | h
      · exact absurd (Nat.dvd_of_mem_primeFactors hp) hnot2
      · exact h
    have hn_gt1 : 1 < n := by
      by_contra hle; have hn1 : n = 1 := by omega
      subst hn1; simp at hprod
    obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd hn_gt1.ne'
    have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp.1, hp.2, hn0⟩
    by_cases hcard : n.primeFactors.card = 1
    · obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard
      have hr_full : r ^ n.factorization r = n := by
        have := (Nat.prod_primeFactors_pow_factorization hn0).symm
        rwa [hr, Finset.prod_singleton] at this
      rw [hr, Finset.prod_singleton, hr_full] at hprod; omega
    · have hgt1 : 1 < n.primeFactors.card := by
        have : 0 < n.primeFactors.card := Finset.card_pos.mpr ⟨p, hpmem⟩; omega
      obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp hgt1
      have h1 : 2 ∣ 1 + q₁ ^ n.factorization q₁ := by
        have : q₁ ^ n.factorization q₁ % 2 = 1 := by rw [Nat.pow_mod, hodd q₁ hq₁, one_pow]; norm_num
        omega
      have h2 : 2 ∣ 1 + q₂ ^ n.factorization q₂ := by
        have : q₂ ^ n.factorization q₂ % 2 = 1 := by rw [Nat.pow_mod, hodd q₂ hq₂, one_pow]; norm_num
        omega
      have hd4 : 4 ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
        rw [← Finset.mul_prod_erase n.primeFactors _ hq₁,
            ← Finset.mul_prod_erase (n.primeFactors.erase q₁) _ (Finset.mem_erase.mpr ⟨hne.symm, hq₂⟩),
            ← mul_assoc]
        exact dvd_mul_of_dvd_left (mul_dvd_mul h1 h2) _
      rw [hprod] at hd4
      have : n % 2 = 0 := by omega
      exact hnot2 (Nat.dvd_of_mod_eq_zero this)
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hfac_ge1 : 1 ≤ n.factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization hn0).mp h2dvd
  have hne : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by positivity
  have h1 := congrArg (fun m => m.factorization 2) hprod
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0, Finsupp.coe_add, Pi.add_apply,
      Nat.prime_two.factorization_self, add_comm 1] at h1
  rw [← Finset.add_sum_erase n.primeFactors (fun p => (1 + p ^ n.factorization p).factorization 2) h2mem] at h1
  have h2odd : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    refine Nat.factorization_eq_zero_of_not_dvd ?_
    have : 2 ^ n.factorization 2 % 2 = 0 :=
      Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
    omega
  rw [h2odd, zero_add] at h1
  rw [← Nat.factorization_def n Nat.prime_two]
  exact h1.symm

theorem sol : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R3_H2_R1.H3 := by
  intro n hn hprod
  have hv2 := euler_v2_aux n hn hprod
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  rw [hfac2, hv2]
  calc (n.primeFactors.erase 2).card = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
    _ ≤ ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 :=
      Finset.sum_le_sum fun p hp => by
        obtain ⟨hp2, hp_pf⟩ := Finset.mem_erase.mp hp
        have hpo : p % 2 = 1 := (Nat.prime_of_mem_primeFactors hp_pf).eq_two_or_odd.resolve_left hp2
        have hpow : p ^ n.factorization p % 2 = 1 := by rw [Nat.pow_mod, hpo, one_pow]; norm_num
        exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp (Nat.dvd_of_mod_eq_zero (by omega))

end W44P_Erdos1052_R3H2R3H3R2H4R3H2R1H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R3_H2_R1.H3 :=
  W44P_Erdos1052_R3H2R3H3R2H4R3H2R1H3.sol
