import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2_H2_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R3.H1.R2.H2.R1.H1

Credit: @DPS0340
-/

namespace W32P_Erdos1052_R2H2R3H1R1H1R3H1R2H2R1H1

open scoped BigOperators

theorem sol : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2_H2_R1.H1 := by
  classical
  intro c a hc ha S b u hS hbal q hq hq_odd hqc hq2
  have hc0 : c ≠ 0 := by obtain ⟨k, hk⟩ := hc; omega
  have h2c : ¬ 2 ∣ c := by obtain ⟨k, hk⟩ := hc; omega
  have h2not : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have h2a0 : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hu_eq : u = (1 + 2 ^ a) * ∏ r ∈ c.primeFactors, (1 + r ^ c.factorization r) := by
    have hfac : ∀ p : ℕ, (2 ^ a * c).factorization p = (if 2 = p then a else 0) + c.factorization p := by
      intro p
      rw [Nat.factorization_mul h2a0 hc0, Nat.prime_two.factorization_pow]
      simp [Finsupp.single_apply, eq_comm]
    have hc2 : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
    dsimp only [u, b]
    rw [Nat.primeFactors_mul h2a0 hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
        Finset.singleton_union, Finset.prod_insert h2not, hfac]
    simp only [if_true, hc2, add_zero]
    congr 1
    refine Finset.prod_congr rfl fun r hr => ?_
    have hne : 2 ≠ r := fun h => h2not (h ▸ hr)
    rw [hfac, if_neg hne, zero_add]
  have hq2_rhs : q ^ 2 ∣ (2 * (2 ^ a * c)) * ∏ p ∈ S, p := by
    rw [← hbal]
    exact dvd_mul_of_dvd_left (hu_eq.symm ▸ hq2) _
  have hq2_not2 : ¬ q ∣ 2 := by
    intro h
    have : q ≤ 2 := Nat.le_of_dvd (by decide) h
    have hq2' : q ≠ 2 := by obtain ⟨k, hk⟩ := hq_odd; omega
    have := hq.two_le; omega
  have hcop2 : Nat.Coprime q 2 := hq.coprime_iff_not_dvd.mpr hq2_not2
  have hcopc : Nat.Coprime q c := hq.coprime_iff_not_dvd.mpr hqc
  have hcop_left : Nat.Coprime (q ^ 2) (2 * (2 ^ a * c)) :=
    (hcop2.mul_right ((hcop2.pow_right a).mul_right hcopc)).pow_left 2
  have hq2_prod : q ^ 2 ∣ ∏ p ∈ S, p := hcop_left.dvd_of_dvd_mul_left hq2_rhs
  have hprod0 : ∏ p ∈ S, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have hge2 : 2 ≤ (∏ p ∈ S, p).factorization q := (hq.pow_dvd_iff_le_factorization hprod0).mp hq2_prod
  have hle1 : (∏ p ∈ S, p).factorization q ≤ 1 := by
    rw [Nat.factorization_prod (fun p hp => (hS p hp).1.ne_zero), Finsupp.finsetSum_apply]
    have hsum : ∑ p ∈ S, p.factorization q = ∑ p ∈ S, (if p = q then 1 else 0) :=
      Finset.sum_congr rfl fun p hp => by rw [(hS p hp).1.factorization, Finsupp.single_apply]
    rw [hsum, Finset.sum_ite_eq']
    split_ifs <;> omega
  omega

end W32P_Erdos1052_R2H2R3H1R1H1R3H1R2H2R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2_H2_R1.H1 :=
  W32P_Erdos1052_R2H2R3H1R1H1R3H1R2H2R1H1.sol
