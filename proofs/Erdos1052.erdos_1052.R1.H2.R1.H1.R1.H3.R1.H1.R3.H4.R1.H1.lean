import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H4_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

private lemma not_sq_two_zmod3 : ¬ IsSquare (2 : ZMod 3) := by
  rintro ⟨r, hr⟩
  fin_cases r <;> revert hr <;> decide

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H4_R1.H1 := by
  intro n p hn h3 hp hp24 ha4 hb4 hda hdb
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have hp4 : p % 4 = 1 := by omega
  have hp8 : ¬ (p % 8 = 1 ∨ p % 8 = 7) := by omega
  have hnsq2 : ¬ IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff hp2).not.mpr hp8
  have hnsq3 : ¬ IsSquare (3 : ZMod p) := by
    change ¬ IsSquare ((3 : ℕ) : ZMod p)
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp4 (by decide : (3 : ℕ) ≠ 2)]
    have hp3_mod : (p : ZMod 3) = (2 : ZMod 3) := by
      have : p % 3 = 2 := by omega
      rw [← Nat.mod_add_div p 3, this]
      push_cast
      ring_nf
      rfl
    rw [hp3_mod]
    exact not_sq_two_zmod3
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro hz
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp hz))
  have h3_ne0 : (3 : ZMod p) ≠ 0 := by
    intro hz
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 p).mp hz))
  have h2_half : (2 : ZMod p) ^ (p / 2) = -1 :=
    (ZMod.pow_div_two_eq_neg_one_or_one p h2_ne0).resolve_left (mt (ZMod.euler_criterion p h2_ne0).mpr hnsq2)
  have h3_half : (3 : ZMod p) ^ (p / 2) = -1 :=
    (ZMod.pow_div_two_eq_neg_one_or_one p h3_ne0).resolve_left (mt (ZMod.euler_criterion p h3_ne0).mpr hnsq3)
  have hhalf_eq : p / 2 = 2 * (p / 4) := by omega
  have dvd_pow_succ_of_mod (z e : ℕ) (he4 : e % 4 = 2) (hde : p / 4 ∣ e / 2)
      (hz_half : (z : ZMod p) ^ (p / 2) = -1) : p ∣ 1 + z ^ e := by
    obtain ⟨u, hu⟩ := hde
    have hou : Odd u := by
      rw [Nat.odd_iff]
      by_contra! hev
      have hu2 : u % 2 = 0 := by omega
      have : (e / 2) % 2 = 0 := by rw [hu, Nat.mul_mod, hu2, mul_zero]; simp
      omega
    have he_eq : e = (p / 2) * u := by
      have : e = 2 * (e / 2) := by omega
      rw [this, hu, hhalf_eq]
      ring
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [he_eq, pow_mul, hz_half, hou.neg_one_pow]
    ring
  have hd2 : p ∣ 1 + 2 ^ (n.factorization 2) := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact dvd_pow_succ_of_mod 2 (padicValNat 2 n) ha4 hda h2_half
  have hd3 : p ∣ 1 + 3 ^ (n.factorization 3) :=
    dvd_pow_succ_of_mod 3 (n.factorization 3) hb4 hdb h3_half
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2mem : 2 ∈ n.primeFactors := by
    have ha_ne0 : n.factorization 2 ≠ 0 := by
      rw [Nat.factorization_def n Nat.prime_two]; omega
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos ha_ne0, hn0⟩
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn0⟩
  have hpair_sub : ({2, 3} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> assumption
  have hprod_eq : ∏ q ∈ n.primeFactors, (1 + q ^ (n.factorization q)) = 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn0]
    exact (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).2
  have hpair_dvd : (1 + 2 ^ (n.factorization 2)) * (1 + 3 ^ (n.factorization 3)) ∣ 2 * n := by
    rw [← hprod_eq]
    have hpair_prod : (∏ q ∈ ({2, 3} : Finset ℕ), (1 + q ^ (n.factorization q))) =
        (1 + 2 ^ (n.factorization 2)) * (1 + 3 ^ (n.factorization 3)) := by simp
    rw [← hpair_prod]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hpair_sub
  have hp_sq_2n : p ^ 2 ∣ 2 * n := by
    rw [sq]
    exact dvd_trans (mul_dvd_mul hd2 hd3) hpair_dvd
  have hcop : Nat.Coprime (p ^ 2) 2 :=
    ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_left 2
  exact hcop.dvd_of_dvd_mul_left hp_sq_2n
