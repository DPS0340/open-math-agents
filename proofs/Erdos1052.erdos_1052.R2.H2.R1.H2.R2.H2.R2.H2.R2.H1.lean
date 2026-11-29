import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H2_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H2.R2.H2.R2.H1

Credit: @DPS0340
-/

namespace W46P_Erdos1052_R2H2R1H2R2H2R2H2R2H1

open scoped BigOperators

theorem sol : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H2_R2.H1 := by
  intro q e a S hqodd ha hS heq
  have h1a0 : 1 + 2 ^ a ≠ 0 := by positivity
  have h1q0 : 1 + q ^ e ≠ 0 := by positivity
  have hS10 : ∏ p ∈ S, (1 + p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have h2a0 : 2 ^ (a + 1) ≠ 0 := by positivity
  have hq0 : q ≠ 0 := by obtain ⟨k, rfl⟩ := hqodd; omega
  have hqe0 : q ^ e ≠ 0 := pow_ne_zero e hq0
  have hSp0 : ∏ p ∈ S, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have hfac := congrArg (fun x => x.factorization 2) heq
  rw [Nat.factorization_mul (mul_ne_zero h1a0 h1q0) hS10,
      Nat.factorization_mul h1a0 h1q0,
      Nat.factorization_mul (mul_ne_zero h2a0 hqe0) hSp0,
      Nat.factorization_mul h2a0 hqe0] at hfac
  simp only [Finsupp.add_apply] at hfac
  have h1a_v2 : (1 + 2 ^ a).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have h2d : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    intro h
    have := (Nat.dvd_add_left h2d).mp h
    omega
  have h2a_v2 : (2 ^ (a + 1)).factorization 2 = a + 1 := by
    rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
  have hqe_v2 : (q ^ e).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have h2q : 2 ∣ q := Nat.prime_two.dvd_of_dvd_pow h
    obtain ⟨k, rfl⟩ := hqodd
    omega
  have hSp_v2 : (∏ p ∈ S, p).factorization 2 = 0 := by
    rw [Nat.factorization_prod (fun p hp => (hS p hp).1.ne_zero), Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [(hS p hp).1.factorization, Finsupp.single_eq_of_ne (Ne.symm (hS p hp).2)]
  have hS1_v2 : (∏ p ∈ S, (1 + p)).factorization 2 = ∑ p ∈ S, (1 + p).factorization 2 := by
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply]
  rw [h1a_v2, h2a_v2, hqe_v2, hSp_v2, hS1_v2] at hfac
  omega

end W46P_Erdos1052_R2H2R1H2R2H2R2H2R2H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H2_R2.H1 :=
  W46P_Erdos1052_R2H2R1H2R2H2R2H2R2H1.sol
