import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Proof of `Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R1.H1.R1.H1.R1.H1`:
Core-coupled primitive Fermat-root primes (`¬ Nat.Coprime (p + 1) c`) when `c` is an odd prime power
are bounded in number by `c.factorization q`, where `q` is the unique prime factor of `c`.
-/

namespace OMA.Proof_Erdos1052_Up83727_H1

open Finset
open scoped BigOperators Classical

theorem solution_aux :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro c hc_odd _ hc_card _ hc25
  obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hc_card
  have hq_mem : q ∈ c.primeFactors := by rw [hq_eq]; simp
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_dvd_c : q ∣ c := Nat.dvd_of_mem_primeFactors hq_mem
  have hq_ne2 : q ≠ 2 := by
    intro h2; subst h2
    obtain ⟨k, hk⟩ := hc_odd
    have := Nat.mod_eq_zero_of_dvd hq_dvd_c
    omega
  refine ⟨c.factorization q, fun a S => ?_⟩
  dsimp only
  intro _ _ _ hSprime heq _
  set D1 := S.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧
    2 * a ∣ p - 1 ∧ 2 * a + 1 ≤ p ∧ ¬ Nat.Coprime (p + 1) c)
  have hq_each : ∀ p ∈ D1, q ∣ 1 + p := by
    intro p hp
    have hnc : ¬ Nat.Coprime (p + 1) c := (Finset.mem_filter.mp hp).2.2.2.2.2
    have hg_ne1 : Nat.gcd (p + 1) c ≠ 1 := hnc
    obtain ⟨r, hr_pr, hr_dvd⟩ := Nat.exists_prime_and_dvd hg_ne1
    have hr_c : r ∣ c := dvd_trans hr_dvd (Nat.gcd_dvd_right _ _)
    have hr_p1 : r ∣ p + 1 := dvd_trans hr_dvd (Nat.gcd_dvd_left _ _)
    have hr_mem : r ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_pr, hr_c, by omega⟩
    rw [hq_eq, Finset.mem_singleton] at hr_mem
    subst hr_mem
    rwa [add_comm]
  have hq_pow_S : q ^ D1.card ∣ ∏ p ∈ S, (1 + p) := by
    have h1 : q ^ D1.card ∣ ∏ p ∈ D1, (1 + p) := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ hq_each
    exact dvd_trans h1 (Finset.prod_dvd_prod_of_subset D1 S (fun p => 1 + p) (Finset.filter_subset _ _))
  have hq_pow_rhs : q ^ D1.card ∣ (2 * (2 ^ a * c)) * ∏ p ∈ S, p := by
    rw [← heq]
    exact dvd_mul_of_dvd_right hq_pow_S _
  have hcop_2 : Nat.Coprime (q ^ D1.card) (2 * 2 ^ a) := by
    have h2 : Nat.Coprime q 2 := (Nat.coprime_primes hq_pr Nat.prime_two).mpr hq_ne2
    exact (h2.mul_right (h2.pow_right a)).pow_left D1.card
  have hcop_S : Nat.Coprime (q ^ D1.card) (∏ p ∈ S, p) := by
    refine Nat.Coprime.pow_left _ (Nat.Coprime.prod_right fun p hpS => ?_)
    have hp_pr := (hSprime p hpS).1
    have hp_nb := (hSprime p hpS).2
    have hne : q ≠ p := fun h => hp_nb (h ▸ dvd_mul_of_dvd_right hq_dvd_c (2 ^ a))
    exact (Nat.coprime_primes hq_pr hp_pr).mpr hne
  have hq_pow_c : q ^ D1.card ∣ c := by
    have hrw : (2 * (2 ^ a * c)) * ∏ p ∈ S, p = ((2 * 2 ^ a) * ∏ p ∈ S, p) * c := by ring
    rw [hrw] at hq_pow_rhs
    exact (hcop_2.mul_right hcop_S).dvd_of_dvd_mul_left hq_pow_rhs
  exact (hq_pr.pow_dvd_iff_le_factorization (by omega)).mp hq_pow_c

end OMA.Proof_Erdos1052_Up83727_H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1.H1 :=
  OMA.Proof_Erdos1052_Up83727_H1.solution_aux
