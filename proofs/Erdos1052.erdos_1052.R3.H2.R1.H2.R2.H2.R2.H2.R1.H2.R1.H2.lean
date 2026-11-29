import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R2.H2.R1.H2.R1.H2

Credit: @DPS0340
-/

namespace W73P_Erdos1052_R3H2R1H2R2H2R2H2R1H2R1H2

open scoped BigOperators

theorem sol : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1_H2_R1.H2 := by
  intro n hn ha hprod
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2dvd : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn.ne').mpr (by omega)
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn.ne'⟩
  have hsplit : (1 + 2 ^ padicValNat 2 n) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← hfac2, Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem, hprod]
  have hpow_dvd : 2 ^ padicValNat 2 n ∣ n := by
    rw [← hfac2]; exact Nat.ordProj_dvd n 2
  have hcop : Nat.Coprime (2 ^ padicValNat 2 n + 1) (2 ^ (padicValNat 2 n + 1)) := by
    refine Nat.Coprime.pow_right _ ?_
    rw [Nat.coprime_two_right]
    have h2e : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    obtain ⟨k, hk⟩ := h2e
    exact ⟨k, by omega⟩
  constructor
  · have heq : (2 ^ padicValNat 2 n + 1) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
        2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
      have hdiv := Nat.mul_div_cancel' hpow_dvd
      calc (2 ^ padicValNat 2 n + 1) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)
          = (1 + 2 ^ padicValNat 2 n) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by ring
        _ = 2 * n := hsplit
        _ = 2 * (2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n)) := by rw [hdiv]
        _ = 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by rw [pow_succ]; ring
    have hdvd : (2 ^ padicValNat 2 n + 1) ∣ 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) :=
      ⟨_, heq.symm⟩
    exact hcop.dvd_of_dvd_mul_left hdvd
  · have hPne : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
    have hodd_fac : (1 + 2 ^ padicValNat 2 n).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      have h2e : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
      omega
    have hL : ((1 + 2 ^ padicValNat 2 n) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)).factorization 2 =
        ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
      rw [Nat.factorization_mul (by positivity) hPne, Finsupp.add_apply, hodd_fac, zero_add,
        Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finset_sum_apply]
    have hR : (2 * n).factorization 2 = padicValNat 2 n + 1 := by
      rw [Nat.factorization_mul (by omega) hn.ne', Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two, hfac2]; omega
    rw [hsplit] at hL
    omega

end W73P_Erdos1052_R3H2R1H2R2H2R2H2R1H2R1H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1_H2_R1.H2 :=
  W73P_Erdos1052_R3H2R1H2R2H2R2H2R1H2R1H2.sol
