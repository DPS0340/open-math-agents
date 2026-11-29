import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1.H1 := by
  intro n hn
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdvd : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  have hqpos : 0 < n / 2 ^ padicValNat 2 n :=
    Nat.div_pos (Nat.le_of_dvd hn hdvd) (by positivity)
  have hsub : n.primeFactors ⊆ insert 2 (n / 2 ^ padicValNat 2 n).primeFactors := by
    intro p hp
    rcases eq_or_ne p 2 with rfl | hp2
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, ?_, hqpos.ne'⟩)
      have hp_dvd : p ∣ 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) := by
        rw [Nat.mul_div_cancel' hdvd]
        exact Nat.dvd_of_mem_primeFactors hp
      have hcop : Nat.Coprime p (2 ^ padicValNat 2 n) :=
        ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) Nat.prime_two).mpr hp2).pow_right _
      exact hcop.dvd_of_dvd_mul_left hp_dvd
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
