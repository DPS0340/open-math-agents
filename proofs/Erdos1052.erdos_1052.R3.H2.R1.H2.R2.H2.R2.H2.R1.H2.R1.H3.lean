import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R2.H2.R1.H2.R1.H3

Credit: @DPS0340
-/

namespace W72P_Erdos1052_R3H2R1H2R2H2R2H2R1H2R1H3

open scoped BigOperators

theorem sol : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1_H2_R1.H3 := by
  classical
  intro n hn hsum
  have h1 : ∀ p ∈ n.primeFactors.erase 2,
      (1 + if p % 4 = 3 ∧ Odd (n.factorization p) then 1 else 0) ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpf
    have hpo : p % 2 = 1 := hpp.eq_two_or_odd.resolve_left hp2
    split_ifs with h3o
    · rcases h3o with ⟨hp3, k, hk⟩
      have hpow3 : p ^ n.factorization p % 4 = 3 := by
        rw [hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
        have hsq : p ^ 2 % 4 = 1 := by rw [sq, Nat.mul_mod, hp3]
        rw [hsq, one_pow, Nat.one_mod, one_mul, Nat.mod_mod, hp3]
      have h4dvd : 2 ^ 2 ∣ 1 + p ^ n.factorization p := by omega
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h4dvd
    · have hpow1 : p ^ n.factorization p % 2 = 1 := by rw [Nat.pow_mod, hpo, one_pow]; norm_num
      have h2dvd : 2 ∣ 1 + p ^ n.factorization p := by omega
      have := (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp h2dvd
      omega
  have hcard : (n.primeFactors.erase 2).card + ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card =
      ∑ p ∈ n.primeFactors.erase 2, (1 + if p % 4 = 3 ∧ Odd (n.factorization p) then 1 else 0) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_filter]
  rw [hcard, ← hsum]
  exact Finset.sum_le_sum h1

end W72P_Erdos1052_R3H2R1H2R2H2R2H2R1H2R1H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1_H2_R1.H3 :=
  W72P_Erdos1052_R3H2R1H2R2H2R2H2R1H2R1H3.sol
