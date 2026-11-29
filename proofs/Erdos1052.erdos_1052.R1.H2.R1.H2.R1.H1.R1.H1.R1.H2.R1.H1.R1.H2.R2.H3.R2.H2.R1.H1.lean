import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R2_H2_R1

private lemma dvd_prime_mul_step {b p m : ℕ} (hp : p.Prime) (h : b ∣ p * m) :
    b ∣ m ∨ ∃ c, b = p * c ∧ c ∣ m := by
  obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp h
  rcases hp.eq_one_or_self_of_dvd u hu with rfl | rfl
  · left; simpa using hv
  · right; exact ⟨v, rfl, hv⟩

private lemma p223 : Nat.Prime 223 := by norm_num
private lemma p607 : Nat.Prime 607 := by norm_num
private lemma p3967 : Nat.Prime 3967 := by norm_num
private lemma p8191 : Nat.Prime 8191 := by norm_num
private lemma p19423 : Nat.Prime 19423 := by norm_num

private lemma dvd_tail_eq_one_607 {c : ℕ} (hc : c ∣ 607 * (3967 * (8191 * 19423))) (hcpos : 0 < c) (hle : c ≤ 285) : c = 1 := by
  rcases dvd_prime_mul_step p607 hc with h1 | ⟨d, rfl, _⟩
  · rcases dvd_prime_mul_step p3967 h1 with h2 | ⟨d, rfl, _⟩
    · rcases dvd_prime_mul_step p8191 h2 with h3 | ⟨d, rfl, _⟩
      · rcases p19423.eq_one_or_self_of_dvd c h3 with rfl | rfl <;> omega
      · omega
    · omega
  · omega

private lemma dvd_big_small {b : ℕ} (hb : b ∣ 223 * (607 * (3967 * (8191 * 19423)))) (hbpos : 0 < b) (hle : b ≤ 63473) :
    b = 1 ∨ b = 223 ∨ b = 607 ∨ b = 3967 ∨ b = 8191 ∨ b = 19423 := by
  rcases dvd_prime_mul_step p223 hb with h1 | ⟨c, rfl, hc⟩
  · rcases dvd_prime_mul_step p607 h1 with h2 | ⟨c, rfl, hc⟩
    · rcases dvd_prime_mul_step p3967 h2 with h3 | ⟨c, rfl, hc⟩
      · rcases dvd_prime_mul_step p8191 h3 with h4 | ⟨c, rfl, hc⟩
        · rcases p19423.eq_one_or_self_of_dvd b h4 with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · have hc1 : c = 1 := by
            rcases p19423.eq_one_or_self_of_dvd c hc with rfl | rfl <;> omega
          subst hc1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · have hc1 : c = 1 := by
          rcases dvd_prime_mul_step p8191 hc with h4 | ⟨d, rfl, _⟩
          · rcases p19423.eq_one_or_self_of_dvd c h4 with rfl | rfl <;> omega
          · omega
        subst hc1; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · have hc1 : c = 1 := by
        rcases dvd_prime_mul_step p3967 hc with h3 | ⟨d, rfl, _⟩
        · rcases dvd_prime_mul_step p8191 h3 with h4 | ⟨d, rfl, _⟩
          · rcases p19423.eq_one_or_self_of_dvd c h4 with rfl | rfl <;> omega
          · omega
        · omega
      subst hc1; exact Or.inr (Or.inr (Or.inl rfl))
  · have hc1 : c = 1 := dvd_tail_eq_one_607 hc (by omega) (by omega)
    subst hc1; exact Or.inr (Or.inl rfl)

private lemma dvd_20615_mem {c : ℕ} (hc : c ∣ 5 * (7 * (19 * 31))) :
    c ∈ ([1, 5, 7, 19, 31, 35, 95, 133, 155, 217, 589, 665, 1085, 2945, 4123, 20615] : List ℕ) := by
  have p5 : Nat.Prime 5 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have p19 : Nat.Prime 19 := by norm_num
  have p31 : Nat.Prime 31 := by norm_num
  rcases dvd_prime_mul_step p5 hc with h1 | ⟨d1, rfl, h1⟩ <;>
  rcases dvd_prime_mul_step p7 h1 with h2 | ⟨d2, rfl, h2⟩ <;>
  rcases dvd_prime_mul_step p19 h2 with h3 | ⟨d3, rfl, h3⟩
  · rcases p31.eq_one_or_self_of_dvd c h3 with rfl | rfl <;> simp
  · rcases p31.eq_one_or_self_of_dvd d3 h3 with rfl | rfl <;> simp
  · rcases p31.eq_one_or_self_of_dvd d2 h3 with rfl | rfl <;> simp
  · rcases p31.eq_one_or_self_of_dvd d3 h3 with rfl | rfl <;> simp
  · rcases p31.eq_one_or_self_of_dvd d1 h3 with rfl | rfl <;> simp
  · rcases p31.eq_one_or_self_of_dvd d3 h3 with rfl | rfl <;> simp
  · rcases p31.eq_one_or_self_of_dvd d2 h3 with rfl | rfl <;> simp
  · rcases p31.eq_one_or_self_of_dvd d3 h3 with rfl | rfl <;> simp

private lemma prime_gt_not_mod {z p : ℕ} (hz : z.Prime) (hp : p < z) (hp1 : 1 < p) : z % p ≠ 0 := by
  intro hm
  rcases hz.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero hm) with rfl | rfl <;> omega

private lemma prod_factor_eq :
    2 ^ 16 * 3 * 5 * 7 * 19 * 31 * 223 * 607 * 3967 * 8191 * 19423 =
      3 * ((2 ^ 16 * (5 * (7 * (19 * 31)))) * (223 * (607 * (3967 * (8191 * 19423))))) := by
  ring

private lemma pow2_mem_list {d : ℕ} (hd : d ∣ 2 ^ 16) :
    d ∈ ([1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536] : List ℕ) := by
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  interval_cases k <;> simp

private def zValid (z : ℕ) : Prop :=
  41249 ≤ z ∧ z ≤ 63472 ∧ z % 3 = 1 ∧ z % 2 ≠ 0 ∧ z % 7 ≠ 0 ∧ z % 11 ≠ 0 ∧
  z % 19 ≠ 0 ∧ z % 23 ≠ 0 ∧ z % 29 ≠ 0 ∧ (2 * z - 1) % 11 ≠ 0

private lemma pin_d {d m z : ℕ} (hdm : d ∈ ([1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536] : List ℕ))
    (heq : d * m = z + 1) (hz : zValid z) :
    41250 ≤ d * m ∧ d * m ≤ 63473 := by
  rcases hz with ⟨h1, h2, _⟩
  omega

private lemma elim_m {d z : ℕ} (m : ℕ)
    (hdm : d ∈ ([1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536] : List ℕ))
    (hm_gt : 65536 * m < 41250 ∨ 63473 < m ∨
      ∀ k ∈ ([1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536] : List ℕ),
        ¬ (41250 ≤ k * m ∧ k * m ≤ 63473 ∧
           (k * m - 1) % 3 = 1 ∧ (k * m - 1) % 2 ≠ 0 ∧ (k * m - 1) % 7 ≠ 0 ∧
           (k * m - 1) % 11 ≠ 0 ∧ (k * m - 1) % 19 ≠ 0 ∧ (k * m - 1) % 23 ≠ 0 ∧
           (k * m - 1) % 29 ≠ 0 ∧ (2 * (k * m - 1) - 1) % 11 ≠ 0))
    (heq : d * m = z + 1) (hz : zValid z) : False := by
  rcases hz with ⟨hz1, hz2, hm3, hm2, hm7, hm11, hm19, hm23, hm29, hm2z11⟩
  have hd_le : d ≤ 65536 := by fin_cases hdm <;> omega
  have hd_pos : 1 ≤ d := by fin_cases hdm <;> omega
  rcases hm_gt with hsmall | hbig | hall
  · nlinarith
  · nlinarith
  · exact hall d hdm ⟨by omega, by omega, by rwa [heq, Nat.add_sub_cancel],
      by rwa [heq, Nat.add_sub_cancel], by rwa [heq, Nat.add_sub_cancel],
      by rwa [heq, Nat.add_sub_cancel], by rwa [heq, Nat.add_sub_cancel],
      by rwa [heq, Nat.add_sub_cancel], by rwa [heq, Nat.add_sub_cancel],
      by rwa [heq, Nat.add_sub_cancel]⟩

private lemma case_b1 {d c z : ℕ}
    (hdm : d ∈ ([1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536] : List ℕ))
    (hcm : c ∈ ([1, 5, 7, 19, 31, 35, 95, 133, 155, 217, 589, 665, 1085, 2945, 4123, 20615] : List ℕ))
    (heq : d * c = z + 1) (hz : zValid z) : False := by
  fin_cases hcm <;> refine elim_m _ hdm (Or.inr (Or.inr ?_)) heq hz <;> decide

private lemma case_b223 {d c z : ℕ}
    (hdm : d ∈ ([1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536] : List ℕ))
    (hcm : c ∈ ([1, 5, 7, 19, 31, 35, 95, 133, 155, 217, 589, 665, 1085, 2945, 4123, 20615] : List ℕ))
    (heq : d * (c * 223) = z + 1) (hz : zValid z) : False := by
  fin_cases hcm <;> refine elim_m _ hdm (Or.inr (Or.inr ?_)) heq hz <;> decide

private lemma case_b607 {d c z : ℕ}
    (hdm : d ∈ ([1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536] : List ℕ))
    (hcm : c ∈ ([1, 5, 7, 19, 31, 35, 95, 133, 155, 217, 589, 665, 1085, 2945, 4123, 20615] : List ℕ))
    (heq : d * (c * 607) = z + 1) (hz : zValid z) : False := by
  fin_cases hcm <;> refine elim_m _ hdm (Or.inr (Or.inr ?_)) heq hz <;> decide

private lemma case_b3967 {d c z : ℕ}
    (hdm : d ∈ ([1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536] : List ℕ))
    (hcm : c ∈ ([1, 5, 7, 19, 31, 35, 95, 133, 155, 217, 589, 665, 1085, 2945, 4123, 20615] : List ℕ))
    (heq : d * (c * 3967) = z + 1) (hz : zValid z) : False := by
  fin_cases hcm <;> refine elim_m _ hdm (Or.inr (Or.inr ?_)) heq hz <;> decide

private lemma case_b8191 {d c z : ℕ}
    (hdm : d ∈ ([1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536] : List ℕ))
    (hcm : c ∈ ([1, 5, 7, 19, 31, 35, 95, 133, 155, 217, 589, 665, 1085, 2945, 4123, 20615] : List ℕ))
    (heq : d * (c * 8191) = z + 1) (hz : zValid z) : False := by
  fin_cases hcm <;> refine elim_m _ hdm (Or.inr (Or.inr ?_)) heq hz <;> decide

private lemma case_b19423 {d c z : ℕ}
    (hdm : d ∈ ([1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536] : List ℕ))
    (hcm : c ∈ ([1, 5, 7, 19, 31, 35, 95, 133, 155, 217, 589, 665, 1085, 2945, 4123, 20615] : List ℕ))
    (heq : d * (c * 19423) = z + 1) (hz : zValid z) : False := by
  fin_cases hcm <;> refine elim_m _ hdm (Or.inr (Or.inr ?_)) heq hz <;> decide

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R2_H2_R1.H1 := by
  intro z hzp hz1 hz2 hzm3 h2z hdvd
  rw [prod_factor_eq] at hdvd
  have hcop3 : Nat.Coprime (z + 1) 3 :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  have hdvd1 := hcop3.dvd_of_dvd_mul_left hdvd
  obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp hdvd1
  have hab_pos : 0 < a * b := by omega
  have ha_pos : 0 < a := Nat.pos_of_mul_pos_right hab_pos
  have hb_pos : 0 < b := Nat.pos_of_mul_pos_left hab_pos
  have hb_le : b ≤ 63473 := by
    have : 1 * b ≤ a * b := Nat.mul_le_mul_right b ha_pos
    omega
  obtain ⟨d, c, hd, hc, hdc⟩ := Nat.dvd_mul.mp ha
  have hdm := pow2_mem_list hd
  have hcm := dvd_20615_mem hc
  have hzv : zValid z := ⟨hz1, hz2, hzm3,
    prime_gt_not_mod hzp (by omega) (by omega),
    prime_gt_not_mod hzp (by omega) (by omega),
    prime_gt_not_mod hzp (by omega) (by omega),
    prime_gt_not_mod hzp (by omega) (by omega),
    prime_gt_not_mod hzp (by omega) (by omega),
    prime_gt_not_mod hzp (by omega) (by omega),
    prime_gt_not_mod h2z (by omega) (by omega)⟩
  rcases dvd_big_small hb hb_pos hb_le with rfl | rfl | rfl | rfl | rfl | rfl
  · exact case_b1 hdm hcm (by linarith) hzv
  · exact case_b223 hdm hcm (by linarith) hzv
  · exact case_b607 hdm hcm (by linarith) hzv
  · exact case_b3967 hdm hcm (by linarith) hzv
  · exact case_b8191 hdm hcm (by linarith) hzv
  · exact case_b19423 hdm hcm (by linarith) hzv
