import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1
import Mathlib

/-!
# Pre-verified proof of PR #40195 H1 (`Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1`)
Credit: @DPS0340
-/

namespace Scratch40195H1

open Finset

theorem non_simple_supplier_pair_bound :
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
        5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
        ∀ q ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 1 + q →
        (p = r ∨ p = 2 ∨ r = 2 ∨ p ∣ c ∨ r ∣ c) → min p r ≤ B := by
  intro c hc_odd _
  have hc_pos : 0 < c := by obtain ⟨k, rfl⟩ := hc_odd; omega
  refine ⟨max 2 c, fun a S _ _ _ hSprime hEq q hq p r hp hr hpr hcases => ?_⟩
  rcases hcases with rfl | rfl | rfl | hpc | hrc
  · by_cases hp2 : p = 2
    · subst hp2; exact (min_le_left 2 2).trans (le_max_left 2 c)
    by_cases hpc : p ∣ c
    · exact (min_le_left p p).trans ((Nat.le_of_dvd hc_pos hpc).trans (le_max_right 2 c))
    exfalso
    have hdvd_rhs : p * p ∣ (2 * (2 ^ a * c)) * ∏ x ∈ S, x := by
      rw [← hEq]
      exact dvd_mul_of_dvd_right (hpr.trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hq)) _
    have hnot_dvd_2b : ¬ p ∣ 2 * (2 ^ a * c) := by
      intro hd
      rcases hp.dvd_mul.mp hd with h2 | hac
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
      · rcases hp.dvd_mul.mp hac with h2a | hc'
        · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2a))
        · exact hpc hc'
    have hcop : Nat.Coprime (p * p) (2 * (2 ^ a * c)) :=
      (hp.coprime_iff_not_dvd.mpr hnot_dvd_2b).mul_left (hp.coprime_iff_not_dvd.mpr hnot_dvd_2b)
    have hpp_S : p * p ∣ ∏ x ∈ S, x := hcop.dvd_of_dvd_mul_left hdvd_rhs
    have hp_S : p ∣ ∏ x ∈ S, x := (dvd_mul_right p p).trans hpp_S
    obtain ⟨s, hsS, hps⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hp_S
    have hps_eq : p = s := (Nat.prime_dvd_prime_iff_eq hp (hSprime s hsS).1).mp hps
    have hp_mem : p ∈ S := hps_eq ▸ hsS
    rw [← Finset.mul_prod_erase S (fun x => x) hp_mem] at hpp_S
    have hp_erase : p ∣ ∏ x ∈ S.erase p, x := (Nat.mul_dvd_mul_iff_left hp.pos).mp hpp_S
    obtain ⟨s', hs'E, hps'⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hp_erase
    have hps'_eq : p = s' :=
      (Nat.prime_dvd_prime_iff_eq hp (hSprime s' (Finset.mem_of_mem_erase hs'E)).1).mp hps'
    exact (Finset.ne_of_mem_erase hs'E) hps'_eq.symm
  · exact (min_le_left 2 r).trans (le_max_left 2 c)
  · exact (min_le_right p 2).trans (le_max_left 2 c)
  · exact (min_le_left p r).trans ((Nat.le_of_dvd hc_pos hpc).trans (le_max_right 2 c))
  · exact (min_le_right p r).trans ((Nat.le_of_dvd hc_pos hrc).trans (le_max_right 2 c))

end Scratch40195H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1.H1 := Scratch40195H1.non_simple_supplier_pair_bound
