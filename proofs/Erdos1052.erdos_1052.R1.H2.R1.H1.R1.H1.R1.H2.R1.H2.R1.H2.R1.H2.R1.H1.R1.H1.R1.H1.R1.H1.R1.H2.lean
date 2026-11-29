import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-! Dual congruence a mod 976 = 488 and a mod 848 = 424 forces two distinct suppliers of 43. -/

private theorem no_upn_488_424 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 13)
    (b5 : padicValNat 2 n % 976 = 488)
    (b9 : padicValNat 2 n % 848 = 424) : False := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h h3pf (by norm_num) hsimple
  rw [he] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨_, S2, S3, _, _, _, _, _⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP hK E
  rw [← ha] at b5 b9
  have h8 : n.factorization 2 % (2 * 8) = 8 := by omega
  have h53 : 53 ∣ 2 * (n.factorization 2 / 976) + 1 :=
    Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 53 61)
      ⟨2 * (n.factorization 2 / 848) + 1, by omega⟩
  obtain ⟨t, ht⟩ := h53
  have h25864 : n.factorization 2 % (2 * 25864) = 25864 := by omega
  have d8 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul (d := 8) h8
  have d2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul (d := 25864) h25864
  rw [show (2:ℕ) ^ 25864 = (2 ^ 200) ^ 129 * 2 ^ 64 by rw [← pow_mul, ← pow_add]] at d2
  have g257 := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : (257:ℕ) ∣ 2 ^ 8 + 1).trans d8)
  have g103457 := S2 103457 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : (103457:ℕ) ∣ (2 ^ 200) ^ 129 * 2 ^ 64 + 1).trans d2)
  exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 103457 g103457
    (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n h hiff he
  intros
  exact (no_upn_488_424 h hiff he (by assumption) (by assumption)).elim
