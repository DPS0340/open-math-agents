import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H1_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R3.H1.R1.H1

Credit: @DPS0340
-/

namespace W37P_Erdos1052_R2H2R1H3R1H1R3H1R1H1

open scoped BigOperators

theorem sol : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H1_R1.H1 := by
  intro d k a T hd ha _ hT hbal
  have hd0 : d ≠ 0 := by obtain ⟨m, hm⟩ := hd; omega
  have h2d : ¬ 2 ∣ d := by obtain ⟨m, hm⟩ := hd; omega
  have hT0 : ∏ p ∈ T, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hT p hp).1.ne_zero
  have hT10 : ∏ p ∈ T, (1 + p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hpow0 : (2 : ℕ) ^ (a + 1 - k) ≠ 0 := pow_ne_zero _ (by decide)
  have hseed2 : (2 ^ a + 1).factorization 2 = 0 := by
    refine Nat.factorization_eq_zero_of_not_dvd ?_
    have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    omega
  have hfac := congrArg (fun m => m.factorization 2) hbal
  rw [Nat.factorization_mul (by positivity) hT10, Finsupp.add_apply, hseed2, zero_add,
      Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (mul_ne_zero hpow0 hd0) hT0, Finsupp.add_apply,
      Nat.factorization_mul hpow0 hd0, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2d, add_zero,
      Nat.factorization_prod (fun p hp => (hT p hp).1.ne_zero), Finsupp.finsetSum_apply] at hfac
  have hT_v2 : ∑ p ∈ T, p.factorization 2 = 0 :=
    Finset.sum_eq_zero fun p hp => by
      rw [(hT p hp).1.factorization, Finsupp.single_eq_of_ne (hT p hp).2.1.symm]
  rw [hT_v2, add_zero] at hfac
  exact hfac

end W37P_Erdos1052_R2H2R1H3R1H1R3H1R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H1_R1.H1 :=
  W37P_Erdos1052_R2H2R1H3R1H1R3H1R1H1.sol
