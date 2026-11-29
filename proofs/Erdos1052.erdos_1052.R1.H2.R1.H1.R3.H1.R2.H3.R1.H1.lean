import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R2.H3.R1.H1

Credit: @DPS0340
-/

namespace W16P_Erdos1052_R1H2R1H1R3H1R2H3R1H1

open scoped BigOperators

theorem sol : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R1.H1 := by
  intro n hpos hsum
  refine ⟨?_, ?_⟩
  · let O := n.primeFactors.erase 2
    let Q := O.filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))
    have hge1 : ∀ p ∈ O, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
      intro p hp
      obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hp
      have hodd : Odd p := (Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2
      exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp (odd_one.add_odd hodd.pow).two_dvd
    have hge2 : ∀ p ∈ Q, 2 ≤ (1 + p ^ n.factorization p).factorization 2 := by
      intro p hp
      obtain ⟨_, hp4, ⟨k, hk⟩⟩ := Finset.mem_filter.mp hp
      rw [hk]
      have hsq : (p * p) % 4 = 1 := by rw [Nat.mul_mod, hp4]
      have hpow4 : p ^ (2 * k + 1) % 4 = 3 := by
        rw [pow_succ, pow_mul, pow_two, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, hp4]; norm_num
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp (by omega : 2 ^ 2 ∣ 1 + p ^ (2 * k + 1))
    have hsplit : ∑ p ∈ O, (1 + p ^ n.factorization p).factorization 2
        = ∑ p ∈ Q, (1 + p ^ n.factorization p).factorization 2 +
          ∑ p ∈ O \ Q, (1 + p ^ n.factorization p).factorization 2 := by
      rw [add_comm, Finset.sum_sdiff (Finset.filter_subset _ _)]
    have hQ_le : 2 * Q.card ≤ ∑ p ∈ Q, (1 + p ^ n.factorization p).factorization 2 := by
      calc 2 * Q.card = ∑ _p ∈ Q, 2 := by simp [mul_comm]
        _ ≤ ∑ p ∈ Q, (1 + p ^ n.factorization p).factorization 2 := Finset.sum_le_sum hge2
    have hS_le : (O \ Q).card ≤ ∑ p ∈ O \ Q, (1 + p ^ n.factorization p).factorization 2 := by
      calc (O \ Q).card = ∑ _p ∈ O \ Q, 1 := by simp
        _ ≤ ∑ p ∈ O \ Q, (1 + p ^ n.factorization p).factorization 2 :=
            Finset.sum_le_sum fun p hp => hge1 p (Finset.mem_sdiff.mp hp).1
    have hcard_eq : (O \ Q).card + Q.card = O.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    dsimp only [O, Q] at hsplit hQ_le hS_le hcard_eq
    omega
  · intro z d hz hz2 h2dz hdf
    rw [← hdf]
    by_cases hd0 : d = 0
    · subst hd0
      simp only [Nat.factorization_zero, Finsupp.zero_apply, zero_add, pow_one]
      have := hz.two_le; omega
    · have hpow_le : 2 ^ d.factorization 2 ≤ d :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) (Nat.ordProj_dvd d 2)
      rw [pow_succ']
      omega

end W16P_Erdos1052_R1H2R1H1R3H1R2H3R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R1.H1 :=
  W16P_Erdos1052_R1H2R1H1R3H1R2H3R1H1.sol
