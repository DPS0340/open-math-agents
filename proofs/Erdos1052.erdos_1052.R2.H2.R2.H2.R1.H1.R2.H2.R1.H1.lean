import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

private lemma exists_prime_mod3_eq_two : ∀ M : ℕ, M % 3 = 2 → ∃ w : ℕ, w.Prime ∧ w % 3 = 2 ∧ w ∣ M := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hM
    let p := M.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ M := Nat.minFac_dvd M
    obtain ⟨k, hk⟩ := hpd
    have hk_pos : 0 < k := by
      by_contra hk0
      simp only [not_lt, Nat.le_zero] at hk0
      subst hk0
      omega
    have hk_lt : k < M := by
      have hp1 : 1 < p := hp.one_lt
      nlinarith
    have hpm3 : p % 3 = 1 ∨ p % 3 = 2 := by
      have hpnot3 : ¬ 3 ∣ p := fun h3p => by
        have : 3 ∣ M := h3p.trans ⟨k, hk⟩
        omega
      omega
    rcases hpm3 with hp1 | hp2
    · have hk2 : k % 3 = 2 := by
        have hmul : (p * k) % 3 = (p % 3 * (k % 3)) % 3 := Nat.mul_mod p k 3
        rw [← hk, hM, hp1] at hmul
        omega
      obtain ⟨w, hwp, hw2, hwk⟩ := ih k hk_lt hk2
      exact ⟨w, hwp, hw2, hwk.trans ⟨p, by linarith⟩⟩
    · exact ⟨p, hp, hp2, ⟨k, hk⟩⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H2_R1.H1 := by
  intro q a hqp hq3 hodd hqd
  have : Fact q.Prime := ⟨hqp⟩
  obtain ⟨m, rfl⟩ := hodd
  have hz0 : ((2 ^ (2 * m + 1) + 1 : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hqd
  have hsq : IsSquare (-2 : ZMod q) := by
    refine ⟨(2 : ZMod q) ^ (m + 1), ?_⟩
    have h1 : (2 : ZMod q) ^ (2 * m + 1) + 1 = 0 := by exact_mod_cast hz0
    have h2 : (2 : ZMod q) ^ (m + 1) * (2 : ZMod q) ^ (m + 1) = 2 * (2 : ZMod q) ^ (2 * m + 1) := by
      rw [← pow_add]
      have : (m + 1) + (m + 1) = (2 * m + 1) + 1 := by omega
      rw [this, pow_succ']
    linear_combination -2 * h1 - h2
  have hmod8 : q % 8 = 1 ∨ q % 8 = 3 :=
    (ZMod.exists_sq_eq_neg_two_iff (p := q) (by omega)).mp hsq
  have hv1 : q % 8 = 1 → (1 + q).factorization 2 = 1 := by
    intro hq1
    have hd1 : 2 ^ 1 ∣ 1 + q := by omega
    have hnd2 : ¬ 2 ^ 2 ∣ 1 + q := by omega
    have hge1 : 1 ≤ (1 + q).factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp hd1
    have hlt2 : ¬ 2 ≤ (1 + q).factorization 2 := fun h2 =>
      hnd2 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr h2)
    omega
  have hv2 : q % 8 = 3 → (1 + q).factorization 2 = 2 := by
    intro hq3_8
    have hd2 : 2 ^ 2 ∣ 1 + q := by omega
    have hnd3 : ¬ 2 ^ 3 ∣ 1 + q := by omega
    have hge2 : 2 ≤ (1 + q).factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp hd2
    have hlt3 : ¬ 3 ≤ (1 + q).factorization 2 := fun h3 =>
      hnd3 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr h3)
    omega
  refine ⟨hmod8, hv1, hv2, ?_⟩
  intro hq19
  have hfac2 : (1 + q).factorization 2 = 2 := hv2 (by omega)
  have hord_eq : ordCompl[2] (1 + q) = (1 + q) / 4 := by
    change (1 + q) / 2 ^ (1 + q).factorization 2 = (1 + q) / 4
    rw [hfac2]
    rfl
  have hord_mod3 : ordCompl[2] (1 + q) % 3 = 2 := by
    rw [hord_eq]
    omega
  obtain ⟨w, hwp, hw2, hwd⟩ := exists_prime_mod3_eq_two _ hord_mod3
  have hw_ne2 : w ≠ 2 := by
    intro rfl
    exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + q ≠ 0) hwd
  exact ⟨w, hwp, hw_ne2, hw2, hwd⟩
