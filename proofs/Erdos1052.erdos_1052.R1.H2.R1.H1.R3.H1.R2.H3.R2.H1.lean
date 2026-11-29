import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R2.H3.R2.H1

Credit: @DPS0340
-/

namespace W24P_Erdos1052_R1H2R1H1R3H1R2H3R2H1

open scoped BigOperators

theorem sol : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R2.H1 := by
  intro n hn S hS S_even S_odd P hsum
  have hn0 : n ≠ 0 := hn.2.ne'
  have hdisj_eo : Disjoint S_even S_odd :=
    Finset.disjoint_filter.mpr fun q _ he ho => (Nat.not_even_iff_odd.mpr ho) he
  have hunion_eo : S_even ∪ S_odd = S := by
    ext q
    simp only [S_even, S_odd, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left,
      fun hq => (Nat.even_or_odd _).imp (fun h => ⟨hq, h⟩) (fun h => ⟨hq, h⟩)⟩
  have heven_one : ∀ q ∈ S_even, (1 + q ^ n.factorization q).factorization 2 = 1 := by
    intro q hq
    obtain ⟨hqS, hqe⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq_prime, hq2, _⟩ := (hS q).mp hqS
    obtain ⟨k, hk⟩ := hqe
    have hq_odd : q % 2 = 1 := by
      rcases hq_prime.eq_two_or_odd with rfl | h
      · exact absurd rfl hq2
      · exact h
    have hsq : (q ^ 2) % 4 = 1 := by
      rw [sq, Nat.mul_mod]
      have : q % 4 = 1 ∨ q % 4 = 3 := by omega
      rcases this with h | h <;> rw [h]
    have hpow : q ^ n.factorization q % 4 = 1 := by
      rw [hk, ← two_mul, pow_mul, Nat.pow_mod, hsq, one_pow]
      norm_num
    have h4 : (1 + q ^ n.factorization q) % 4 = 2 := by omega
    have hne : 1 + q ^ n.factorization q ≠ 0 := by positivity
    have hge1 : 1 ≤ (1 + q ^ n.factorization q).factorization 2 := by
      rw [← Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne, pow_one]
      omega
    have hlt2 : ¬ 2 ≤ (1 + q ^ n.factorization q).factorization 2 := by
      rw [← Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne]
      omega
    omega
  have hdisj_SP : Disjoint S P := by
    rw [Finset.disjoint_left]
    intro p hpS hpP
    obtain ⟨hp_prime, _, hp2d⟩ := (hS p).mp hpS
    have hfac1 : n.factorization p = 1 := (Finset.mem_filter.mp hpP).2.2
    have hge2 : 2 ≤ n.factorization p :=
      (Nat.Prime.pow_dvd_iff_le_factorization hp_prime hn0).mp hp2d
    omega
  have hunion_SP : n.primeFactors.erase 2 = S ∪ P := by
    ext p
    simp only [Finset.mem_erase, Nat.mem_primeFactors, Finset.mem_union, P, Finset.mem_filter, hS]
    constructor
    · rintro ⟨hp2, hp_prime, hpd, -⟩
      have hge1 : 1 ≤ n.factorization p :=
        (Nat.Prime.dvd_iff_one_le_factorization hp_prime hn0).mp hpd
      by_cases h1 : n.factorization p = 1
      · right; exact ⟨⟨hp_prime, hpd, hn0⟩, hp2, h1⟩
      · left
        exact ⟨hp_prime, hp2, (Nat.Prime.pow_dvd_iff_le_factorization hp_prime hn0).mpr (by omega)⟩
    · rintro (⟨hp_prime, hp2, hp2d⟩ | ⟨⟨hp_prime, hpd, -⟩, hp2, -⟩)
      · exact ⟨hp2, hp_prime, dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hp2d, hn0⟩
      · exact ⟨hp2, hp_prime, hpd, hn0⟩
  refine ⟨hdisj_eo, hunion_eo, heven_one, ?_⟩
  rw [hsum, hunion_SP, Finset.sum_union hdisj_SP, ← hunion_eo, Finset.sum_union hdisj_eo]
  congr 1
  · congr 1
    calc ∑ q ∈ S_even, (1 + q ^ n.factorization q).factorization 2
        = ∑ _q ∈ S_even, 1 := Finset.sum_congr rfl fun q hq => heven_one q hq
      _ = S_even.card := by simp
  · exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]

end W24P_Erdos1052_R1H2R1H1R3H1R2H3R2H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R2.H1 :=
  W24P_Erdos1052_R1H2R1H1R3H1R2H3R2H1.sol
