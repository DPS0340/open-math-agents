import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R3

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2.R2.H3.R3.H2

The odd prime factors of `n` partition cleanly into `S` (multiplicity `≥ 2`, equivalently `p ^ 2 ∣ n`)
and `P` (multiplicity `= 1`), giving `Disjoint S P`, `S ∪ P = n.primeFactors.erase 2`, and
`(∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) = n / 2 ^ padicValNat 2 n`.
-/

namespace OMA.Proof_Erdos1052_Up85373_H2

open scoped BigOperators

theorem solution_aux :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R3.H2 := by
  intro n hn S hS
  dsimp only
  intro ha
  set P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set a := padicValNat 2 n
  have hn0 : n ≠ 0 := hn.2.ne'
  have hS_ge2 : ∀ p ∈ S, p ∈ n.primeFactors ∧ p ≠ 2 ∧ 2 ≤ n.factorization p := by
    intro p hp
    rcases (hS p).mp hp with ⟨hpr, hp2, hsq⟩
    have hpn : p ∣ n := dvd_trans ⟨p, by ring⟩ hsq
    have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr, hpn, hn0⟩
    have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hpr.ne_zero) hn0).mpr hsq p
    rw [hpr.factorization_pow, Finsupp.single_eq_same] at hle
    exact ⟨hmem, hp2, hle⟩
  have hdisj : Disjoint S P := by
    rw [Finset.disjoint_left]
    intro p hpS hpP
    have h2 := (hS_ge2 p hpS).2.2
    have h1 := (Finset.mem_filter.mp hpP).2.2
    omega
  have hunion : S ∪ P = n.primeFactors.erase 2 := by
    ext p
    simp only [Finset.mem_union, Finset.mem_erase, P, Finset.mem_filter]
    constructor
    · rintro (hpS | ⟨hpf, hp2, _⟩)
      · exact ⟨(hS_ge2 p hpS).2.1, (hS_ge2 p hpS).1⟩
      · exact ⟨hp2, hpf⟩
    · rintro ⟨hp2, hpf⟩
      have hpr := Nat.prime_of_mem_primeFactors hpf
      have hge1 : 1 ≤ n.factorization p :=
        (hpr.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hpf)
      by_cases h1 : n.factorization p = 1
      · exact Or.inr ⟨hpf, hp2, h1⟩
      · left
        rw [hS p]
        refine ⟨hpr, hp2, ?_⟩
        exact dvd_trans (Nat.pow_dvd_pow p (by omega : 2 ≤ n.factorization p)) (Nat.ordProj_dvd n p)
  have hprod : (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) = n / 2 ^ a := by
    have hP_pow : ∏ p ∈ P, p = ∏ p ∈ P, p ^ n.factorization p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2.2, pow_one]
    rw [hP_pow, ← Finset.prod_union hdisj, hunion]
    have hfac2 : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
    have h2dvd : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr (by omega)
    have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
    have hself := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization,
        ← Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem,
        hfac2] at hself
    have hdiv := Nat.mul_div_cancel_left (∏ x ∈ n.primeFactors.erase 2, x ^ n.factorization x)
      (pow_pos (by decide : 0 < 2) a)
    rw [hself] at hdiv
    exact hdiv.symm
  exact ⟨hdisj, hunion, hprod⟩

end OMA.Proof_Erdos1052_Up85373_H2

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R3.H2 :=
  OMA.Proof_Erdos1052_Up85373_H2.solution_aux
