import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R1_H2_R1.H1 := by
  intro n S hn h2 h5 hS hlarge hcap T hT
  refine (TailBudgetArithmetic.subtotal ?_).trans hcap
  intro p hpT
  obtain ⟨hp, hpmod3, hp5, hpdvd⟩ := hT p hpT
  have hn0 : n ≠ 0 := hn.2.ne'
  have hp2 : p ≠ 2 := by omega
  have hcop : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
  have hpn : p ∣ n :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R1.Fermat.component_divisor
      hn Nat.prime_two h2 hcop (by simpa [Nat.factorization_def n Nat.prime_two] using hpdvd)
  rw [hS]
  refine ⟨hp, hp2, ?_⟩
  by_contra hnp2
  have hep1 : n.factorization p = 1 := by
    have hle := mt (hp.pow_dvd_iff_le_factorization hn0).mpr hnp2
    have hge := hp.factorization_pos_of_dvd hn0 hpn
    omega
  have hn52 : ¬ 5 ^ 2 ∣ n := by
    intro h5sq
    have h5S : 5 ∈ S := (hS 5).mpr ⟨by decide, by decide, h5sq⟩
    have := hlarge 5 h5S
    omega
  have he51 : n.factorization 5 = 1 := by
    have hle := mt ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hn0).mpr hn52
    have hge := (by decide : Nat.Prime 5).factorization_pos_of_dvd hn0 h5
    omega
  obtain ⟨_, hprod⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn0] at hprod
  have hsub : ({5, p} : Finset ℕ) ⊆ n.primeFactors := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨Nat.mem_primeFactors.mpr ⟨by decide, h5, hn0⟩, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩⟩
  have hdvd := Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => 1 + x ^ n.factorization x) hsub
  rw [Finset.prod_insert (by simpa using (by omega : 5 ≠ p)), Finset.prod_singleton, he51, hep1, pow_one, pow_one, hprod] at hdvd
  have h3_6 : 3 ∣ 1 + 5 := by decide
  have h3_p : 3 ∣ 1 + p := by omega
  have h9_2n : 3 ^ 2 ∣ 2 * n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul h3_6 h3_p).trans hdvd
  have h9_n : 3 ^ 2 ∣ n := (by decide : Nat.Coprime (3 ^ 2) 2).dvd_of_dvd_mul_left h9_2n
  have h3S : 3 ∈ S := (hS 3).mpr ⟨by decide, by decide, h9_n⟩
  have := hlarge 3 h3S
  omega
