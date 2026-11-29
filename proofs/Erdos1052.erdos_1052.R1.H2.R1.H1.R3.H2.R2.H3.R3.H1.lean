import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R3

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2.R2.H3.R3.H1

Every odd prime `p ∈ n.primeFactors.erase 2` has `2 ∣ 1 + p ^ e`, so
`1 ≤ (1 + p ^ e).factorization 2`. If in addition `p % 4 = 3` and `Odd e`, then
`p ^ e % 4 = 3`, so `4 ∣ 1 + p ^ e` and `2 ≤ (1 + p ^ e).factorization 2`.
Summing over `n.primeFactors.erase 2` yields the Subbarao-Wall bound.
-/

namespace OMA.Proof_Erdos1052_Up85373_H1

open scoped BigOperators

private lemma odd_pow_mod4 {p e : ℕ} (hp : p % 4 = 3) (he : Odd e) :
    p ^ e % 4 = 3 := by
  rcases he with ⟨k, rfl⟩
  rw [pow_add, pow_one, pow_mul]
  have hp2 : p ^ 2 % 4 = 1 := by
    rw [sq, Nat.mul_mod, hp]
  rw [Nat.mul_mod, Nat.pow_mod, hp2, one_pow, Nat.one_mod, hp]

theorem solution_aux :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R3.H1 := by
  intro n _ hsum
  set T := n.primeFactors.erase 2
  set F := T.filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))
  have hterm : ∀ p ∈ T,
      (1 + if p % 4 = 3 ∧ Odd (n.factorization p) then 1 else 0) ≤
        (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    have hp_odd : Odd p := hp_pr.odd_of_ne_two hp2
    have hpow_odd : Odd (p ^ n.factorization p) := hp_odd.pow
    have hne0 : 1 + p ^ n.factorization p ≠ 0 := by omega
    split_ifs with hc
    · have hmod := odd_pow_mod4 hc.1 hc.2
      have h4dvd : 2 ^ 2 ∣ 1 + p ^ n.factorization p := by
        rw [Nat.dvd_iff_mod_eq_zero]
        omega
      have hle := (Nat.factorization_le_iff_dvd (by decide : (2 ^ 2 : ℕ) ≠ 0) hne0).mpr h4dvd 2
      rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same] at hle
      exact hle
    · have h2dvd : 2 ∣ 1 + p ^ n.factorization p := by
        rcases hpow_odd with ⟨m, hm⟩
        exact ⟨m + 1, by omega⟩
      exact (Nat.prime_two.dvd_iff_one_le_factorization hne0).mp h2dvd
  have hsum_le :
      ∑ p ∈ T, (1 + if p % 4 = 3 ∧ Odd (n.factorization p) then 1 else 0) ≤
        ∑ p ∈ T, (1 + p ^ n.factorization p).factorization 2 :=
    Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.sum_boole, Nat.cast_id] at hsum_le
  rw [← hsum] at hsum_le
  exact hsum_le

end OMA.Proof_Erdos1052_Up85373_H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R3.H1 :=
  OMA.Proof_Erdos1052_Up85373_H1.solution_aux
