import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1_H1_R1

/-!
Proof of `Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H2.R1.H2.R1.H1.R1.H1`:
Elementary mod-3, mod-5, mod-8 arithmetic and coprimality for the Aurifeuillean
factors `L = 2^(2k+1) + 1 - 2^(k+1)` and `M = 2^(2k+1) + 1 + 2^(k+1)` when `5 ∣ L`
and a prime `p ≥ 13` divides `L / 5`.
-/

namespace OMA.Proof_Erdos1052_Up80417_H1

private lemma two_pow_mod_five (n : ℕ) : 2 ^ n % 5 = 2 ^ (n % 4) % 5 := by
  have h1 : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  conv_lhs => rw [h1, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod]
  norm_num

private lemma two_pow_mod_three (n : ℕ) : 2 ^ n % 3 = 2 ^ (n % 2) % 3 := by
  have h1 : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
  conv_lhs => rw [h1, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod]
  norm_num

private lemma two_pow_mod_eight {n : ℕ} (hn : 3 ≤ n) : 2 ^ n % 8 = 0 := by
  have h1 : 8 ∣ 2 ^ n := by
    have : (8 : ℕ) = 2 ^ 3 := by norm_num
    rw [this]
    exact pow_dvd_pow 2 hn
  exact Nat.mod_eq_zero_of_dvd h1

theorem solution_aux :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1_H1_R1.H1 := by
  intro k p hk1 hp hp13
  dsimp only
  intro h5L hpL
  set L := 2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)
  set M := 2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)
  have hpow_le : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL_add : L + 2 ^ (k + 1) = 2 ^ (2 * k + 1) + 1 := by
    dsimp only [L]; omega
  -- Mod 5 determines k % 4 ∈ {1, 2}
  have hL_mod5 : L % 5 = 0 := Nat.mod_eq_zero_of_dvd h5L
  have h2k1_5 : 2 ^ (2 * k + 1) % 5 = 2 ^ ((2 * k + 1) % 4) % 5 := two_pow_mod_five (2 * k + 1)
  have hk1_5 : 2 ^ (k + 1) % 5 = 2 ^ ((k + 1) % 4) % 5 := two_pow_mod_five (k + 1)
  have hadd5 : (L + 2 ^ (k + 1)) % 5 = (2 ^ (2 * k + 1) + 1) % 5 := congrArg (· % 5) hL_add
  rw [Nat.add_mod L, Nat.add_mod (2 ^ (2 * k + 1)), hL_mod5, h2k1_5, hk1_5] at hadd5
  have hM_mod5_eq : M % 5 = (2 ^ ((2 * k + 1) % 4) % 5 + 1 + 2 ^ ((k + 1) % 4) % 5) % 5 := by
    dsimp only [M]
    rw [Nat.add_mod (2 ^ (2 * k + 1) + 1), Nat.add_mod (2 ^ (2 * k + 1)), h2k1_5, hk1_5]
    omega
  have hk4_cases : k % 4 = 1 ∨ k % 4 = 2 := by
    have hlt : k % 4 < 4 := Nat.mod_lt k (by norm_num)
    interval_cases h : k % 4
    · have h1 : (2 * k + 1) % 4 = 1 := by omega
      have h2 : (k + 1) % 4 = 1 := by omega
      rw [h1, h2] at hadd5; norm_num at hadd5
    · exact Or.inl rfl
    · exact Or.inr rfl
    · have h1 : (2 * k + 1) % 4 = 3 := by omega
      have h2 : (k + 1) % 4 = 0 := by omega
      rw [h1, h2] at hadd5; norm_num at hadd5
  -- Eliminate k = 1, 2 (and k = 3, 4 already excluded by k % 4 ∈ {1, 2})
  have hk_ne1 : k ≠ 1 := by
    intro h1; subst h1
    have hL5 : L / 5 = 1 := by dsimp only [L]; norm_num
    rw [hL5] at hpL
    have := Nat.le_of_dvd (by norm_num) hpL
    omega
  have hk_ne2 : k ≠ 2 := by
    intro h2; subst h2
    have hL5 : L / 5 = 5 := by dsimp only [L]; norm_num
    rw [hL5] at hpL
    have := Nat.le_of_dvd (by norm_num) hpL
    omega
  have hk5 : 5 ≤ k := by omega
  -- Mod 8
  have h2k1_8 : 2 ^ (2 * k + 1) % 8 = 0 := two_pow_mod_eight (by omega)
  have hk1_8 : 2 ^ (k + 1) % 8 = 0 := two_pow_mod_eight (by omega)
  have hM8 : M % 8 = 1 := by
    dsimp only [M]
    rw [Nat.add_mod (2 ^ (2 * k + 1) + 1), Nat.add_mod (2 ^ (2 * k + 1)), h2k1_8, hk1_8]
  have hL8 : L % 8 = 1 := by
    have hadd8 : (L + 2 ^ (k + 1)) % 8 = (2 ^ (2 * k + 1) + 1) % 8 := congrArg (· % 8) hL_add
    rw [Nat.add_mod L, Nat.add_mod (2 ^ (2 * k + 1)), h2k1_8, hk1_8] at hadd8
    omega
  have hL5_8 : (L / 5) % 8 = 5 := by
    have hmul : 5 * (L / 5) = L := Nat.mul_div_cancel' h5L
    have hmod : (5 * (L / 5)) % 8 = 1 := by rw [hmul]; exact hL8
    rw [Nat.mul_mod] at hmod
    omega
  -- Coprime L M
  have hCop : Nat.Coprime L M := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hne
    have hqL : q ∣ L := dvd_trans hqg (Nat.gcd_dvd_left L M)
    have hqM : q ∣ M := dvd_trans hqg (Nat.gcd_dvd_right L M)
    have hML : L + 2 ^ (k + 2) = M := by
      have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [show k + 2 = (k + 1) + 1 by omega, pow_succ']
      dsimp only [M]; omega
    have hq2pow : q ∣ 2 ^ (k + 2) := (Nat.dvd_add_right hqL).mp (hML.symm ▸ hqM)
    have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hq2pow)
    have h2L : 2 ∣ L := hq2 ▸ hqL
    have := Nat.mod_eq_zero_of_dvd h2L
    omega
  -- Mod 3 and branch split
  have h2k1_3 : 2 ^ (2 * k + 1) % 3 = 2 := by
    rw [two_pow_mod_three (2 * k + 1), show (2 * k + 1) % 2 = 1 by omega]
    norm_num
  have hk1_3 : 2 ^ (k + 1) % 3 = 2 ^ ((k + 1) % 2) % 3 := two_pow_mod_three (k + 1)
  have hadd3 : (L + 2 ^ (k + 1)) % 3 = (2 ^ (2 * k + 1) + 1) % 3 := congrArg (· % 3) hL_add
  rw [Nat.add_mod L, Nat.add_mod (2 ^ (2 * k + 1)), h2k1_3, hk1_3] at hadd3
  have hM3_eq : M % 3 = (2 + 1 + 2 ^ ((k + 1) % 2) % 3) % 3 := by
    dsimp only [M]
    rw [Nat.add_mod (2 ^ (2 * k + 1) + 1), Nat.add_mod (2 ^ (2 * k + 1)), h2k1_3, hk1_3]
    omega
  refine ⟨hk5, hCop, hL5_8, hM8, ?_⟩
  rcases hk4_cases with hk4 | hk4
  · left
    have h1 : (2 * k + 1) % 4 = 3 := by clear * - hk4; omega
    have h2 : (k + 1) % 4 = 2 := by clear * - hk4; omega
    have h3 : (k + 1) % 2 = 0 := by clear * - hk4; omega
    rw [h1, h2] at hM_mod5_eq
    rw [h3] at hadd3 hM3_eq
    have hL3 : L % 3 = 2 := by
      have h0 : 2 ^ 0 % 3 = 1 := by decide
      rw [h0] at hadd3
      clear * - hadd3
      omega
    have hM5 : M % 5 = 3 := by rw [hM_mod5_eq]; norm_num
    have hM3 : M % 3 = 1 := by rw [hM3_eq]; norm_num
    exact ⟨hk4, hM5, hL3, hM3⟩
  · right
    have hk6 : 6 ≤ k := by clear * - hk5 hk4; omega
    have h1 : (2 * k + 1) % 4 = 1 := by clear * - hk4; omega
    have h2 : (k + 1) % 4 = 3 := by clear * - hk4; omega
    have h3 : (k + 1) % 2 = 1 := by clear * - hk4; omega
    rw [h1, h2] at hM_mod5_eq
    rw [h3] at hadd3 hM3_eq
    have hL3 : L % 3 = 1 := by
      have h0 : 2 ^ 1 % 3 = 2 := by decide
      rw [h0] at hadd3
      clear * - hadd3
      omega
    have hM5 : M % 5 = 1 := by rw [hM_mod5_eq]; norm_num
    have hM3 : M % 3 = 2 := by rw [hM3_eq]; norm_num
    exact ⟨hk4, hk6, hM5, hL3, hM3⟩

end OMA.Proof_Erdos1052_Up80417_H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1_H1_R1.H1 :=
  OMA.Proof_Erdos1052_Up80417_H1.solution_aux
