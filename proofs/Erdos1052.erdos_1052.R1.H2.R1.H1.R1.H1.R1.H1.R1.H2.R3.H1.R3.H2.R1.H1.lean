import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R3_H2_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H1.R3.H2.R1.H1

Credit: @DPS0340
-/

namespace W69P_Erdos1052_R1H2R1H1R1H1R1H1R1H2R3H1R3H2R1H1

open scoped BigOperators

theorem sol : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R3_H2_R1.H1 := by
  intro a P haodd hP heq
  have hP1 : (∏ p ∈ P, (p + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  have hP0 : (∏ p ∈ P, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hP p hp).1.ne_zero
  have hfac := congrArg (fun x => x.factorization 3) heq
  have h3_dvd_2a : 3 ∣ 2 ^ a + 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
    have hpow : (2 ^ (2 * k + 1) + 1) % 3 = 0 := by
      rw [pow_succ, pow_mul, show 2 ^ 2 = 4 by norm_num]
      rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
      norm_num
    exact Nat.dvd_of_mod_eq_zero hpow
  have h2a_pos : 1 ≤ (2 ^ a + 1).factorization 3 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by positivity) h3_dvd_2a
  have hL : (2 ^ a + 1).factorization 3 + (∏ p ∈ P, (p + 1)).factorization 3 ≤
      ((2 ^ a + 1) * 2188 * ∏ p ∈ P, (p + 1)).factorization 3 := by
    rw [Nat.factorization_mul (by positivity) hP1, Nat.factorization_mul (by positivity) (by norm_num),
        Finsupp.coe_add, Pi.add_apply, Finsupp.coe_add, Pi.add_apply]
    omega
  have hprod1 : (∏ p ∈ P, (p + 1)).factorization 3 = ∑ p ∈ P, (p + 1).factorization 3 := by
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finset_sum_apply]
  have hR_2 : (2 ^ (a + 1)).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h => by
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h
      omega
  have hR_2187 : (2187 : ℕ).factorization 3 = 7 := by
    rw [show (2187 : ℕ) = 3 ^ 7 by norm_num, Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same]
  have hR_P : (∏ p ∈ P, p).factorization 3 = 0 := by
    rw [Nat.factorization_prod (fun p hp => (hP p hp).1.ne_zero), Finsupp.finset_sum_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    exact Nat.factorization_eq_zero_of_not_dvd fun h3 =>
      (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp h3).symm
  have hR : (2 ^ (a + 1) * 2187 * ∏ p ∈ P, p).factorization 3 = 7 := by
    rw [Nat.factorization_mul (by positivity) hP0, Nat.factorization_mul (by positivity) (by norm_num),
        Finsupp.coe_add, Pi.add_apply, Finsupp.coe_add, Pi.add_apply, hR_2, hR_2187, hR_P]
  have hcard : (P.filter (fun p => p % 3 = 2)).card ≤ ∑ p ∈ P, (p + 1).factorization 3 := by
    calc (P.filter (fun p => p % 3 = 2)).card
        = ∑ _p ∈ P.filter (fun p => p % 3 = 2), 1 := by simp
      _ ≤ ∑ p ∈ P.filter (fun p => p % 3 = 2), (p + 1).factorization 3 :=
          Finset.sum_le_sum fun p hp => by
            have hmod : p % 3 = 2 := (Finset.mem_filter.mp hp).2
            exact Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by omega) (by omega)
      _ ≤ ∑ p ∈ P, (p + 1).factorization 3 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _
  rw [hR] at hfac
  omega

end W69P_Erdos1052_R1H2R1H1R1H1R1H1R1H2R3H1R3H2R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R3_H2_R1.H1 :=
  W69P_Erdos1052_R1H2R1H1R1H1R1H1R1H2R3H1R3H2R1H1.sol
