import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H1_R2

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R3.H1.R2.H2

For `t ∈ S`, if `ordCompl[2] (1 + t) ≠ 1`, choose an odd prime divisor `z ∣ ordCompl[2] (1 + t)`.
Then `z ∣ 1 + t ∣ u * ∏ p ∈ S, (1 + p) = (2 * b) * ∏ p ∈ S, p = 2^(a+1) * c * ∏ p ∈ S, p`.
Since `z ≠ 2`, either `z ∣ c` (giving `z ∈ c.primeFactors`) or `z ∣ ∏ p ∈ S, p`, forcing `z ∈ S`.
In the latter case `z ≠ t` (since `z ∣ 1 + t`), and `¬ z ∣ 2 ^ a + 1`: otherwise both `2 ^ a + 1 ∣ u`
and `1 + t` are divisible by `z`, so `z ^ 2 ∣ u * ∏ p ∈ S, (1 + p) = (2 * b) * ∏ p ∈ S, p`,
contradicting `((2 * b) * ∏ p ∈ S, p).factorization z = 1` (since `¬ z ∣ b` and `S` is a Finset of
distinct primes).
-/

namespace OMA.Proof_Erdos1052_Up94002_H2

open Finset

theorem solution_aux :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H1_R2.H2 := by
  classical
  intro c a hc ha S b u hSp hEq t htS
  by_cases h1 : ordCompl[2] (1 + t) = 1
  · exact Or.inl h1
  right
  obtain ⟨z, hzp, hz_oc⟩ := Nat.exists_prime_and_dvd h1
  have hz2 : z ≠ 2 := by
    intro h
    subst h
    exact Nat.not_dvd_ordCompl Nat.prime_two (by positivity : 1 + t ≠ 0) hz_oc
  have hz_1t : z ∣ 1 + t := hz_oc.trans (Nat.ordCompl_dvd (1 + t) 2)
  have hz_prod1 : z ∣ ∏ p ∈ S, (1 + p) := hz_1t.trans (Finset.dvd_prod_of_mem _ htS)
  have hz_RHS : z ∣ (2 * b) * ∏ p ∈ S, p := by
    rw [← hEq]
    exact dvd_mul_of_dvd_right hz_prod1 u
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hb0 : b ≠ 0 := by dsimp [b]; positivity
  rcases hzp.dvd_mul.mp hz_RHS with hz_2b | hz_prodS
  · rcases hzp.dvd_mul.mp hz_2b with hz_2 | hz_b
    · exfalso
      exact hz2 ((Nat.prime_dvd_prime_iff_eq hzp Nat.prime_two).mp hz_2)
    · rcases hzp.dvd_mul.mp hz_b with hz_2a | hz_c
      · exfalso
        exact hz2 ((Nat.prime_dvd_prime_iff_eq hzp Nat.prime_two).mp (hzp.dvd_of_dvd_pow hz_2a))
      · exact Or.inl ⟨z, Nat.mem_primeFactors.mpr ⟨hzp, hz_c, hc0⟩, hz_oc⟩
  · right
    obtain ⟨q, hqS, hzq⟩ := (hzp.prime.dvd_finsetProd_iff _).mp hz_prodS
    have hzq_eq : z = q := (Nat.prime_dvd_prime_iff_eq hzp (hSp q hqS).1).mp hzq
    have hzS : z ∈ S := hzq_eq ▸ hqS
    have hzt : z ≠ t := by
      intro h
      subst h
      have h1_dvd : z ∣ 1 := by
        have := Nat.dvd_sub hz_1t (dvd_refl z)
        simpa using this
      exact hzp.ne_one (Nat.dvd_one.mp h1_dvd)
    have hnot_2a1 : ¬ z ∣ 2 ^ a + 1 := by
      intro hz_2a1
      have h2b_mem : 2 ∈ b.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
          dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c, hb0⟩
      have hb_v2 : b.factorization 2 = a := by
        dsimp [b]
        rw [Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply, Nat.factorization_pow]
        have hc_v2 : c.factorization 2 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (fun h =>
            (Nat.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr h))
        simp [hc_v2, Nat.Prime.factorization Nat.prime_two]
      have h2a1_dvd_u : 2 ^ a + 1 ∣ u := by
        have h := Finset.dvd_prod_of_mem (fun p => 1 + p ^ b.factorization p) h2b_mem
        rw [hb_v2, add_comm] at h
        exact h
      have hz_u : z ∣ u := hz_2a1.trans h2a1_dvd_u
      have hz2_LHS : z ^ 2 ∣ u * ∏ p ∈ S, (1 + p) := by
        rw [sq]
        exact mul_dvd_mul hz_u hz_prod1
      rw [hEq] at hz2_LHS
      have hprodS0 : (∏ p ∈ S, p) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun p hp => (hSp p hp).1.ne_zero
      have hRHS0 : (2 * b) * ∏ p ∈ S, p ≠ 0 := by positivity
      have hge2 : 2 ≤ ((2 * b) * ∏ p ∈ S, p).factorization z :=
        (hzp.pow_dvd_iff_le_factorization hRHS0).mp hz2_LHS
      have hRHS_vz : ((2 * b) * ∏ p ∈ S, p).factorization z = 1 := by
        rw [Nat.factorization_mul (by positivity) hprodS0, Finsupp.add_apply]
        have h2b_vz : (2 * b).factorization z = 0 := by
          refine Nat.factorization_eq_zero_of_not_dvd fun h => ?_
          rcases hzp.dvd_mul.mp h with h2 | hb'
          · exact hz2 ((Nat.prime_dvd_prime_iff_eq hzp Nat.prime_two).mp h2)
          · exact (hSp z hzS).2 hb'
        have hS_vz : (∏ p ∈ S, p).factorization z = 1 := by
          rw [Nat.factorization_prod (fun p hp => (hSp p hp).1.ne_zero), Finsupp.finset_sum_apply,
            ← Finset.add_sum_erase S (fun p => p.factorization z) hzS]
          have hzero : ∑ p ∈ S.erase z, p.factorization z = 0 := by
            refine Finset.sum_eq_zero fun p hp => ?_
            have hpne : p ≠ z := (Finset.mem_erase.mp hp).1
            have hpS : p ∈ S := Finset.mem_of_mem_erase hp
            exact Nat.factorization_eq_zero_of_not_dvd fun h =>
              hpne ((Nat.prime_dvd_prime_iff_eq hzp (hSp p hpS).1).mp h).symm
          rw [hzero, add_zero, hzp.factorization_self]
        rw [h2b_vz, hS_vz, zero_add]
      omega
    exact ⟨z, hzS, hzt, hnot_2a1, hz_oc⟩

end OMA.Proof_Erdos1052_Up94002_H2

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H1_R2.H2 :=
  OMA.Proof_Erdos1052_Up94002_H2.solution_aux
