import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3_H3_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2.R3.H3.R3.H1

Credit: @DPS0340
-/

namespace W43P_Erdos1052_R1H2R1H1R3H2R3H3R3H1

open scoped BigOperators

theorem sol : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3_H3_R3.H1 := by
  intro n hn S hS P a ha
  have hn0 : n ≠ 0 := hn.2.ne'
  have hS_sub : ∀ p ∈ S, p ∈ n.primeFactors.erase 2 ∧ 2 ≤ n.factorization p := by
    intro p hpS
    obtain ⟨hp, hp2, hdvd⟩ := (hS p).mp hpS
    have hpn : p ∣ n := dvd_trans (dvd_pow_self p (by norm_num)) hdvd
    refine ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩⟩, ?_⟩
    have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero) hn0).mpr hdvd p
    rw [hp.factorization_pow, Finsupp.single_eq_same] at hle
    exact hle
  have hdisj : Disjoint S P := by
    rw [Finset.disjoint_left]
    intro p hpS hpP
    have h2 := (hS_sub p hpS).2
    have h1 := (Finset.mem_filter.mp hpP).2.2
    omega
  have hunion : S ∪ P = n.primeFactors.erase 2 := by
    ext p
    simp only [P, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (hpS | ⟨hp_pf, hp2, _⟩)
      · exact Finset.mem_erase.mp (hS_sub p hpS).1
      · exact ⟨hp2, hp_pf⟩
    · rintro ⟨hp2, hp_pf⟩
      have hp := Nat.prime_of_mem_primeFactors hp_pf
      have hpos : 1 ≤ n.factorization p :=
        (hp.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hp_pf)
      by_cases h1 : n.factorization p = 1
      · exact Or.inr ⟨hp_pf, hp2, h1⟩
      · have h2 : 2 ≤ n.factorization p := by omega
        have hdvd : p ^ 2 ∣ n := dvd_trans (pow_dvd_pow p h2) (Nat.ordProj_dvd n p)
        exact Or.inl ((hS p).mpr ⟨hp, hp2, hdvd⟩)
  refine ⟨hdisj, hunion, ?_⟩
  have hP_eq : ∏ p ∈ P, p = ∏ p ∈ P, p ^ n.factorization p :=
    Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  rw [hP_eq, ← Finset.prod_union hdisj, hunion]
  have hfac2 : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have h2dvd : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr (by omega)
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hprod : 2 ^ a * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p = n := by
    rw [← hfac2, Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem]
    exact (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hdiv : (2 ^ a * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p) / 2 ^ a =
      ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p :=
    Nat.mul_div_cancel_left _ (by positivity)
  rw [hprod] at hdiv
  exact hdiv.symm

end W43P_Erdos1052_R1H2R1H1R3H2R3H3R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3_H3_R3.H1 :=
  W43P_Erdos1052_R1H2R1H1R3H2R3H3R3H1.sol
