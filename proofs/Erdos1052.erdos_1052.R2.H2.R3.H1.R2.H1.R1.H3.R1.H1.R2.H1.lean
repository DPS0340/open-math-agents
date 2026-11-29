import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1_H1_R2
import Mathlib

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1_H1_R2.H1 := by
  intro a c S hc ha hS bal g hg hg2 hgc hgg
  have hc0 : c ≠ 0 := by
    obtain ⟨k, hk⟩ := hc
    omega
  have h2nc : ¬ 2 ∣ c := by
    obtain ⟨k, hk⟩ := hc
    omega
  have h2a0 : 2 ^ a ≠ 0 := pow_ne_zero a (by decide)
  have h2not_pf : 2 ∉ c.primeFactors := fun hm => h2nc (Nat.dvd_of_mem_primeFactors hm)
  have hpf : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul h2a0 hc0, Nat.primeFactors_pow _ ha.ne',
      Nat.Prime.primeFactors Nat.prime_two, Finset.singleton_union]
  have hprod_u :
      (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * ∏ v ∈ c.primeFactors, (1 + v ^ c.factorization v) := by
    rw [hpf, Finset.prod_insert h2not_pf]
    have hv2 : (2 ^ a * c).factorization 2 = a := by
      rw [Nat.factorization_mul h2a0 hc0, Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.Prime.factorization_self Nat.prime_two, mul_one,
        Nat.factorization_eq_zero_of_not_dvd h2nc, add_zero]
    have hrest :
        (∏ v ∈ c.primeFactors, (1 + v ^ (2 ^ a * c).factorization v)) =
        ∏ v ∈ c.primeFactors, (1 + v ^ c.factorization v) := by
      refine Finset.prod_congr rfl fun v hv => ?_
      have hv_ne2 : v ≠ 2 := fun he => h2not_pf (he ▸ hv)
      have hvp : v.Prime := Nat.prime_of_mem_primeFactors hv
      have hnd2 : ¬ v ∣ 2 ^ a := fun hd =>
        hv_ne2 ((Nat.prime_dvd_prime_iff_eq hvp Nat.prime_two).mp (hvp.dvd_of_dvd_pow hd))
      rw [Nat.factorization_mul h2a0 hc0, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnd2, zero_add]
    rw [hv2, hrest, add_comm 1 (2 ^ a)]
  rw [hprod_u] at bal
  have hdvd_rhs : g * g ∣ (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by
    rw [← bal]
    exact hgg.mul_right _
  have hcop2 : g.Coprime 2 := (Nat.coprime_primes hg Nat.prime_two).mpr hg2
  have hcopc : g.Coprime c := hg.coprime_iff_not_dvd.mpr hgc
  have hcop_g : g.Coprime (2 * (2 ^ a * c)) :=
    hcop2.mul_right ((hcop2.pow_right a).mul_right hcopc)
  have hcop_gg : (g * g).Coprime (2 * (2 ^ a * c)) := hcop_g.mul_left hcop_g
  have hdvd_S : g * g ∣ ∏ p ∈ S, p := hcop_gg.dvd_of_dvd_mul_left hdvd_rhs
  have hsqf : Squarefree (∏ p ∈ S, p) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ (fun p hp => (hS p hp).squarefree)
    intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq)
  exact hg.ne_one (Nat.isUnit_iff.mp (hsqf g hdvd_S))
