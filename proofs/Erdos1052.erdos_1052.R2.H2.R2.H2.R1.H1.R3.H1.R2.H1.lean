import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H1_R2

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R3.H1.R2.H1

Taking the 2-adic valuation of both sides of
`u * ∏ q ∈ S, (1 + q) = (2 * b) * ∏ q ∈ S, q` (with `b = 2 ^ a * c`, `Odd c`, `5 ≤ a`):
- The RHS has 2-adic valuation `a + 1` (since `c` and all `q ∈ S` are odd).
- On the LHS, each `q ∈ c.primeFactors ⊆ b.primeFactors` contributes `≥ 1` to `u.factorization 2`,
  and each `q ∈ (S.erase p).erase r` (`S.card - 2` odd primes) contributes `≥ 1` to
  `(∏ q ∈ S, (1 + q)).factorization 2`.
Hence `c.primeFactors.card + (1 + p).factorization 2 + (1 + r).factorization 2 + (S.card - 2) ≤ a + 1`,
and since `4 ≤ S.card`, `ordProj[2] (1 + p) * ordProj[2] (1 + r) ≤ 2 ^ (a - 1)`.
-/

namespace OMA.Proof_Erdos1052_Up94002_H1

open Finset

theorem solution_aux :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H1_R2.H1 := by
  classical
  intro c a hc ha S b u hS4 hSp hEq p r hpS hrS hpr
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hb0 : b ≠ 0 := by dsimp [b]; positivity
  have hu0 : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => by positivity
  have hprod1_0 : (∏ q ∈ S, (1 + q)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => by positivity
  have hprod_0 : (∏ q ∈ S, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hSp q hq).1.ne_zero
  have h2b : 2 ∣ b := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
  have hS_odd : ∀ q ∈ S, Odd q := by
    intro q hq
    obtain ⟨hq_pr, hq_ndvd⟩ := hSp q hq
    have hq2 : q ≠ 2 := fun h => hq_ndvd (h ▸ h2b)
    exact hq_pr.odd_of_ne_two hq2
  have hRHS_v2 : ((2 * b) * ∏ q ∈ S, q).factorization 2 = a + 1 := by
    have h2b0 : 2 * b ≠ 0 := by positivity
    rw [Nat.factorization_mul h2b0 hprod_0, Finsupp.add_apply]
    have hS_v2 : (∏ q ∈ S, q).factorization 2 = 0 := by
      rw [Nat.factorization_prod (fun q hq => (hSp q hq).1.ne_zero), Finsupp.finset_sum_apply]
      refine Finset.sum_eq_zero fun q hq => ?_
      exact Nat.factorization_eq_zero_of_not_dvd (fun h =>
        (Nat.not_even_iff_odd.mpr (hS_odd q hq)) (even_iff_two_dvd.mpr h))
    have hc_v2 : c.factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun h =>
        (Nat.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr h))
    have h2b_eq : 2 * b = 2 ^ (a + 1) * c := by dsimp [b]; ring
    rw [hS_v2, add_zero, h2b_eq, Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply,
      Nat.factorization_pow, hc_v2, add_zero]
    simp [Nat.Prime.factorization Nat.prime_two]
  have hLHS_v2 : u.factorization 2 + ∑ q ∈ S, (1 + q).factorization 2 = a + 1 := by
    have h := congrArg (fun x => x.factorization 2) hEq
    rw [Nat.factorization_mul hu0 hprod1_0, Finsupp.add_apply, hRHS_v2] at h
    have hS_fac : (∏ q ∈ S, (1 + q)).factorization 2 = ∑ q ∈ S, (1 + q).factorization 2 := by
      rw [Nat.factorization_prod (fun q _ => by positivity), Finsupp.finsetSum_apply]
    rwa [hS_fac] at h
  have hu_ge : c.primeFactors.card ≤ u.factorization 2 := by
    rw [show u.factorization 2 = ∑ q ∈ b.primeFactors, (1 + q ^ b.factorization q).factorization 2 by
      dsimp [u]
      rw [Nat.factorization_prod (fun q _ => by positivity), Finsupp.finset_sum_apply]]
    have hc_sub : c.primeFactors ⊆ b.primeFactors := by
      intro q hq
      obtain ⟨hq_pr, hqc, _⟩ := Nat.mem_primeFactors.mp hq
      exact Nat.mem_primeFactors.mpr ⟨hq_pr, dvd_mul_of_dvd_right hqc _, hb0⟩
    have hge1 : ∀ q ∈ c.primeFactors, 1 ≤ (1 + q ^ b.factorization q).factorization 2 := by
      intro q hq
      obtain ⟨hq_pr, hqc, _⟩ := Nat.mem_primeFactors.mp hq
      have hq2 : q ≠ 2 := fun h => (Nat.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr (h ▸ hqc))
      have hq_odd : Odd q := hq_pr.odd_of_ne_two hq2
      have hpow_odd : Odd (q ^ b.factorization q) := hq_odd.pow
      have h2dvd : 2 ∣ 1 + q ^ b.factorization q := by
        rcases hpow_odd with ⟨k, hk⟩
        exact ⟨k + 1, by omega⟩
      exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by positivity) h2dvd
    calc c.primeFactors.card = ∑ _q ∈ c.primeFactors, 1 := by simp
      _ ≤ ∑ q ∈ c.primeFactors, (1 + q ^ b.factorization q).factorization 2 :=
          Finset.sum_le_sum hge1
      _ ≤ ∑ q ∈ b.primeFactors, (1 + q ^ b.factorization q).factorization 2 :=
          Finset.sum_le_sum_of_subset hc_sub
  have hS_ge : (1 + p).factorization 2 + (1 + r).factorization 2 + (S.card - 2) ≤
      ∑ q ∈ S, (1 + q).factorization 2 := by
    have hr_ep : r ∈ S.erase p := Finset.mem_erase.mpr ⟨hpr.symm, hrS⟩
    have hsplit1 : ∑ q ∈ S, (1 + q).factorization 2 =
        (1 + p).factorization 2 + ∑ q ∈ S.erase p, (1 + q).factorization 2 :=
      (Finset.add_sum_erase S (fun q => (1 + q).factorization 2) hpS).symm
    have hsplit2 : ∑ q ∈ S.erase p, (1 + q).factorization 2 =
        (1 + r).factorization 2 + ∑ q ∈ (S.erase p).erase r, (1 + q).factorization 2 :=
      (Finset.add_sum_erase (S.erase p) (fun q => (1 + q).factorization 2) hr_ep).symm
    have hcard_er : ((S.erase p).erase r).card = S.card - 2 := by
      rw [Finset.card_erase_of_mem hr_ep, Finset.card_erase_of_mem hpS]
      omega
    have hrest : ((S.erase p).erase r).card ≤ ∑ q ∈ (S.erase p).erase r, (1 + q).factorization 2 := by
      calc ((S.erase p).erase r).card = ∑ _q ∈ (S.erase p).erase r, 1 := by simp
        _ ≤ ∑ q ∈ (S.erase p).erase r, (1 + q).factorization 2 := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hqS : q ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)
            have h2dvd : 2 ∣ 1 + q := by
              rcases hS_odd q hqS with ⟨k, hk⟩
              exact ⟨k + 1, by omega⟩
            exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by positivity) h2dvd
    rw [hsplit1, hsplit2]
    omega
  have hbudget : c.primeFactors.card + (1 + p).factorization 2 + (1 + r).factorization 2 +
      (S.card - 2) ≤ a + 1 := by omega
  refine ⟨hbudget, ?_⟩
  have hsum_v2 : (1 + p).factorization 2 + (1 + r).factorization 2 ≤ a - 1 := by omega
  change 2 ^ (1 + p).factorization 2 * 2 ^ (1 + r).factorization 2 ≤ 2 ^ (a - 1)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) hsum_v2

end OMA.Proof_Erdos1052_Up94002_H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H1_R2.H1 :=
  OMA.Proof_Erdos1052_Up94002_H1.solution_aux
