import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1
import Mathlib

namespace OMA.Batch22C_H2

private lemma geom_sum_mul (a n : ℕ) (ha : 1 ≤ a) :
    (a - 1) * (∑ r ∈ Finset.range n, a ^ r) = a ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : 1 ≤ a ^ k := Nat.one_le_pow k a (by omega)
    have h2 : 1 ≤ a ^ k * a := by rw [← pow_succ]; exact Nat.one_le_pow (k + 1) a (by omega)
    rw [pow_succ]
    zify [ha, h1, h2]
    ring

private lemma pow_mod_p_eq_one {p a : ℕ} (ha : 1 ≤ a) (hpa : p ∣ a - 1) (r : ℕ) :
    a ^ r ≡ 1 [MOD p] := by
  have h1 : a ≡ 1 [MOD p] := (Nat.modEq_iff_dvd' ha).mpr hpa |>.symm
  simpa using h1.pow r

private lemma sum_geom_mod_p {p a n : ℕ} (ha : 1 ≤ a) (hpa : p ∣ a - 1) :
    (∑ r ∈ Finset.range n, a ^ r) ≡ n [MOD p] := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact ih.add (pow_mod_p_eq_one ha hpa k)

private lemma pow_mod_p2 {p t : ℕ} (r : ℕ) :
    (1 + p * t) ^ r ≡ 1 + r * p * t [MOD p ^ 2] := by
  induction r with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [pow_succ]
    have hmul := ih.mul_right (1 + p * t)
    have hlin : (1 + k * p * t) * (1 + p * t) ≡ 1 + (k + 1) * p * t [MOD p ^ 2] := by
      have hd : p ^ 2 ∣ k * t * t * p ^ 2 := dvd_mul_left _ _
      have heq : (1 + k * p * t) * (1 + p * t) = (1 + (k + 1) * p * t) + k * t * t * p ^ 2 := by ring
      rw [heq]
      have h0 : k * t * t * p ^ 2 ≡ 0 [MOD p ^ 2] := Nat.modEq_zero_iff_dvd.mpr hd
      simpa using (Nat.ModEq.refl (1 + (k + 1) * p * t)).add h0
    exact hmul.trans hlin

private lemma sum_range_id_mul_two (n : ℕ) : 2 * (∑ r ∈ Finset.range n, r) = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

private lemma not_p2_dvd_geom_sum_p {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : 1 ≤ a) (hpa : p ∣ a - 1) :
    ¬ p ^ 2 ∣ ∑ r ∈ Finset.range p, a ^ r := by
  obtain ⟨t, ht⟩ := hpa
  have ha_eq : a = 1 + p * t := by omega
  have hsum : (∑ r ∈ Finset.range p, (1 + p * t) ^ r) ≡
      (∑ r ∈ Finset.range p, (1 + r * p * t)) [MOD p ^ 2] := by
    have hgen : ∀ n, (∑ r ∈ Finset.range n, (1 + p * t) ^ r) ≡
        (∑ r ∈ Finset.range n, (1 + r * p * t)) [MOD p ^ 2] := by
      intro n
      induction n with
      | zero => simp [Nat.ModEq]
      | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        exact ih.add (pow_mod_p2 k)
    exact hgen p
  have hsum_eval : ∑ r ∈ Finset.range p, (1 + r * p * t) =
      p + p * t * (∑ r ∈ Finset.range p, r) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hp_dvd_tri : p ∣ ∑ r ∈ Finset.range p, r := by
    have htri := sum_range_id_mul_two p
    have hodd : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
    obtain ⟨u, hu⟩ : ∃ u, p - 1 = 2 * u := ⟨(p - 1) / 2, by omega⟩
    have h2 : ∑ r ∈ Finset.range p, r = p * u := by
      have : 2 * (∑ r ∈ Finset.range p, r) = 2 * (p * u) := by rw [htri, hu]; ring
      omega
    exact ⟨u, h2⟩
  have hp2_dvd_term : p ^ 2 ∣ p * t * (∑ r ∈ Finset.range p, r) := by
    rcases hp_dvd_tri with ⟨u, hu⟩
    exact ⟨t * u, by rw [hu]; ring⟩
  intro hdiv
  rw [ha_eq] at hdiv
  have hdiv2 : p ^ 2 ∣ ∑ r ∈ Finset.range p, (1 + r * p * t) :=
    (Nat.modEq_zero_iff_dvd.mp (hsum.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdiv)))
  rw [hsum_eval] at hdiv2
  have hp2_dvd_p : p ^ 2 ∣ p := (Nat.dvd_add_left hp2_dvd_term).mp hdiv2
  have hle := Nat.le_of_dvd hp.pos hp2_dvd_p
  have := hp.two_le
  nlinarith

private lemma lte_upper {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∀ n : ℕ, 0 < n → ∀ a : ℕ, 1 < a → p ∣ a - 1 →
      padicValNat p (a ^ n - 1) ≤ padicValNat p (a - 1) + padicValNat p n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn a ha hpa
    haveI : Fact p.Prime := ⟨hp⟩
    have ha1_ne0 : a - 1 ≠ 0 := by omega
    have han_gt1 : 1 < a ^ n := one_lt_pow₀ ha hn.ne'
    by_cases hpn : p ∣ n
    · obtain ⟨m, hm⟩ := hpn
      have hm_pos : 0 < m := by
        by_contra h0
        have : m = 0 := by omega
        rw [this, mul_zero] at hm; omega
      have hm_lt : m < n := by
        have := hp.two_le
        nlinarith
      have hap_gt1 : 1 < a ^ p := one_lt_pow₀ ha hp.pos.ne'
      have hpa_p : p ∣ a ^ p - 1 := by
        rw [← geom_sum_mul a p (by omega)]
        exact hpa.trans (dvd_mul_right _ _)
      have step1 : padicValNat p ((a ^ p) ^ m - 1) ≤
          padicValNat p (a ^ p - 1) + padicValNat p m := ih m hm_lt hm_pos (a ^ p) hap_gt1 hpa_p
      rw [← pow_mul, ← hm] at step1
      have hgeom_p := geom_sum_mul a p (by omega)
      have hsum_ne0 : (∑ r ∈ Finset.range p, a ^ r) ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hgeom_p
        have := one_lt_pow₀ ha hp.pos.ne'
        omega
      have hv_ap : padicValNat p (a ^ p - 1) =
          padicValNat p (a - 1) + padicValNat p (∑ r ∈ Finset.range p, a ^ r) := by
        rw [← hgeom_p, padicValNat.mul ha1_ne0 hsum_ne0]
      have hv_sum_le1 : padicValNat p (∑ r ∈ Finset.range p, a ^ r) ≤ 1 := by
        by_contra hge
        have h2 : 2 ≤ padicValNat p (∑ r ∈ Finset.range p, a ^ r) := by omega
        have hd2 : p ^ 2 ∣ ∑ r ∈ Finset.range p, a ^ r :=
          (padicValNat_dvd_iff_le hsum_ne0).mpr h2
        exact not_p2_dvd_geom_sum_p hp hp2 (by omega) hpa hd2
      have hv_n : padicValNat p n = 1 + padicValNat p m := by
        rw [hm, padicValNat.mul hp.pos.ne' hm_pos.ne', padicValNat_self]
      omega
    · have hgeom := geom_sum_mul a n (by omega)
      have hsum_ne0 : (∑ r ∈ Finset.range n, a ^ r) ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hgeom
        omega
      have hndvd_sum : ¬ p ∣ ∑ r ∈ Finset.range n, a ^ r := by
        intro hd
        have hm := sum_geom_mod_p (p := p) (n := n) (by omega : 1 ≤ a) hpa
        exact hpn (Nat.modEq_zero_iff_dvd.mp (hm.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))
      have hv_sum0 : padicValNat p (∑ r ∈ Finset.range n, a ^ r) = 0 :=
        padicValNat.eq_zero_of_not_dvd hndvd_sum
      rw [← hgeom, padicValNat.mul ha1_ne0 hsum_ne0, hv_sum0]
      omega

private lemma dvd_five_of_eleven_dvd_three_pow {v : ℕ} (h : 11 ∣ 3 ^ v - 1) : 5 ∣ v := by
  have h1 : 3 ^ v ≡ 1 [MOD 11] :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow v 3 (by norm_num))).mpr h |>.symm
  have hdiv : v = 5 * (v / 5) + v % 5 := (Nat.div_add_mod v 5).symm
  have h35 : 3 ^ 5 ≡ 1 [MOD 11] := by decide
  have hred : 3 ^ v ≡ 3 ^ (v % 5) [MOD 11] := by
    conv_lhs => rw [hdiv, pow_add, pow_mul]
    have hp := h35.pow (v / 5)
    rw [one_pow] at hp
    simpa using hp.mul_right (3 ^ (v % 5))
  have hrem : 3 ^ (v % 5) % 11 = 1 := hred.symm.trans h1
  have hz : v % 5 = 0 := by
    rcases (by omega : v % 5 = 0 ∨ v % 5 = 1 ∨ v % 5 = 2 ∨ v % 5 = 3 ∨ v % 5 = 4)
      with h5 | h5 | h5 | h5 | h5
    · exact h5
    · rw [h5] at hrem; norm_num at hrem
    · rw [h5] at hrem; norm_num at hrem
    · rw [h5] at hrem; norm_num at hrem
    · rw [h5] at hrem; norm_num at hrem
  exact Nat.dvd_of_mod_eq_zero hz

private lemma dvd_three_of_thirteen_dvd_three_pow {v : ℕ} (h : 13 ∣ 3 ^ v - 1) : 3 ∣ v := by
  have h1 : 3 ^ v ≡ 1 [MOD 13] :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow v 3 (by norm_num))).mpr h |>.symm
  have hdiv : v = 3 * (v / 3) + v % 3 := (Nat.div_add_mod v 3).symm
  have h33 : 3 ^ 3 ≡ 1 [MOD 13] := by decide
  have hred : 3 ^ v ≡ 3 ^ (v % 3) [MOD 13] := by
    conv_lhs => rw [hdiv, pow_add, pow_mul]
    have hp := h33.pow (v / 3)
    rw [one_pow] at hp
    simpa using hp.mul_right (3 ^ (v % 3))
  have hrem : 3 ^ (v % 3) % 13 = 1 := hred.symm.trans h1
  have hz : v % 3 = 0 := by
    rcases (by omega : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2) with h3 | h3 | h3
    · exact h3
    · rw [h3] at hrem; norm_num at hrem
    · rw [h3] at hrem; norm_num at hrem
  exact Nat.dvd_of_mod_eq_zero hz

end OMA.Batch22C_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1.H2 := by
  intro v d hv hov hod hdvd hsmall
  have hd0 : d ≠ 0 := by rcases hod with ⟨k, hk⟩; omega
  have h3v_ne0 : 3 ^ v - 1 ≠ 0 := by
    have : 3 ^ 1 ≤ 3 ^ v := Nat.pow_le_pow_right (by norm_num) hv
    omega
  have hprime_11_13 : ∀ p : ℕ, p.Prime → p ∣ d → p = 11 ∨ p = 13 := by
    intro p hp hpd
    have hple : p ≤ 13 := hsmall p hp hpd
    have hp2 : p ≠ 2 := by
      intro h2; rw [h2] at hpd; rcases hod with ⟨k, hk⟩; omega
    have h3dvd : p ∣ 3 ^ v - 1 := hpd.trans hdvd
    have hp2le := hp.two_le
    interval_cases p
    · exact False.elim (hp2 rfl)
    · have h3 : 3 ∣ 3 ^ v := dvd_pow_self 3 hv.ne'
      have h1 : 3 ∣ 1 := by
        have h1le : 1 ≤ 3 ^ v := Nat.one_le_pow v 3 (by norm_num)
        have hadd : 3 ^ v - 1 + 1 = 3 ^ v := Nat.sub_add_cancel h1le
        exact (Nat.dvd_add_right h3dvd).mp (hadd.symm ▸ h3)
      omega
    · exact False.elim (by norm_num at hp)
    · have h1 : 3 ^ v ≡ 1 [MOD 5] :=
        (Nat.modEq_iff_dvd' (Nat.one_le_pow v 3 (by norm_num))).mpr h3dvd |>.symm
      have hdiv : v = 4 * (v / 4) + v % 4 := (Nat.div_add_mod v 4).symm
      have h34 : 3 ^ 4 ≡ 1 [MOD 5] := by decide
      have hred : 3 ^ v ≡ 3 ^ (v % 4) [MOD 5] := by
        conv_lhs => rw [hdiv, pow_add, pow_mul]
        have hpow := h34.pow (v / 4)
        rw [one_pow] at hpow
        simpa using hpow.mul_right (3 ^ (v % 4))
      have hrem : 3 ^ (v % 4) % 5 = 1 := hred.symm.trans h1
      have hv2 : v % 2 = 1 := by rcases hov with ⟨k, hk⟩; omega
      have hlt : v % 4 < 4 := Nat.mod_lt v (by norm_num)
      interval_cases h : v % 4 <;> omega
    · exact False.elim (by norm_num at hp)
    · have h1 : 3 ^ v ≡ 1 [MOD 7] :=
        (Nat.modEq_iff_dvd' (Nat.one_le_pow v 3 (by norm_num))).mpr h3dvd |>.symm
      have hdiv : v = 6 * (v / 6) + v % 6 := (Nat.div_add_mod v 6).symm
      have h36 : 3 ^ 6 ≡ 1 [MOD 7] := by decide
      have hred : 3 ^ v ≡ 3 ^ (v % 6) [MOD 7] := by
        conv_lhs => rw [hdiv, pow_add, pow_mul]
        have hpow := h36.pow (v / 6)
        rw [one_pow] at hpow
        simpa using hpow.mul_right (3 ^ (v % 6))
      have hrem : 3 ^ (v % 6) % 7 = 1 := hred.symm.trans h1
      have hv2 : v % 2 = 1 := by rcases hov with ⟨k, hk⟩; omega
      have hlt : v % 6 < 6 := Nat.mod_lt v (by norm_num)
      interval_cases h : v % 6 <;> omega
    · exact False.elim (by norm_num at hp)
    · exact False.elim (by norm_num at hp)
    · exact False.elim (by norm_num at hp)
    · left; rfl
    · exact False.elim (by norm_num at hp)
    · right; rfl
  set i := d.factorization 11
  set j := d.factorization 13
  have hsub : d.factorization.support ⊆ ({11, 13} : Finset ℕ) := by
    intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    simpa using hprime_11_13 p hp.1 hp.2.1
  have hd_eq : d = 11 ^ i * 13 ^ j := by
    have h1 := (Nat.prod_factorization_pow_eq_self hd0).symm
    rw [h1, Finsupp.prod_of_support_subset _ hsub _ (fun _ _ => pow_zero _)]
    rw [Finset.prod_pair (by decide : (11 : ℕ) ≠ 13)]
  have h11 : 11 ^ i ∣ 121 * v := by
    by_cases hi0 : i = 0
    · rw [hi0, pow_zero]; exact one_dvd _
    · haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
      have h11_dvd_d : 11 ∣ d := by
        rw [hd_eq]
        exact (dvd_pow_self 11 hi0).trans (dvd_mul_right _ _)
      have h5v : 5 ∣ v := OMA.Batch22C_H2.dvd_five_of_eleven_dvd_three_pow (h11_dvd_d.trans hdvd)
      obtain ⟨u, hu⟩ := h5v
      have hu_pos : 0 < u := by
        by_contra h0; have : u = 0 := by omega
        rw [this, mul_zero] at hu; omega
      have h11i_dvd : 11 ^ i ∣ 3 ^ v - 1 := by
        have : 11 ^ i ∣ d := by rw [hd_eq]; exact dvd_mul_right _ _
        exact this.trans hdvd
      have hi_le : i ≤ padicValNat 11 (3 ^ v - 1) :=
        (padicValNat_dvd_iff_le h3v_ne0).mp h11i_dvd
      have hlte := OMA.Batch22C_H2.lte_upper (by decide : Nat.Prime 11) (by decide) u hu_pos (3 ^ 5)
        (by norm_num) (by decide : 11 ∣ 3 ^ 5 - 1)
      rw [← pow_mul, ← hu] at hlte
      have hv242 : padicValNat 11 (3 ^ 5 - 1) = 2 := by
        have : 3 ^ 5 - 1 = 11 ^ 2 * 2 := by norm_num
        rw [this, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
            padicValNat.eq_zero_of_not_dvd (by decide)]
      have hvu_le : padicValNat 11 u ≤ padicValNat 11 v := by
        rw [hu, padicValNat.mul (by norm_num) hu_pos.ne']
        omega
      have hv121 : padicValNat 11 (121 * v) = 2 + padicValNat 11 v := by
        have : 121 * v = 11 ^ 2 * v := by ring
        rw [this, padicValNat.mul (by norm_num) hv.ne', padicValNat.prime_pow]
      exact (padicValNat_dvd_iff_le (by positivity : 121 * v ≠ 0)).mpr (by omega)
  have h13 : 13 ^ j ∣ 13 * v := by
    by_cases hj0 : j = 0
    · rw [hj0, pow_zero]; exact one_dvd _
    · haveI : Fact (Nat.Prime 13) := ⟨by decide⟩
      have h13_dvd_d : 13 ∣ d := by
        rw [hd_eq]
        exact (dvd_pow_self 13 hj0).trans (dvd_mul_left _ _)
      have h3v : 3 ∣ v := OMA.Batch22C_H2.dvd_three_of_thirteen_dvd_three_pow (h13_dvd_d.trans hdvd)
      obtain ⟨u, hu⟩ := h3v
      have hu_pos : 0 < u := by
        by_contra h0; have : u = 0 := by omega
        rw [this, mul_zero] at hu; omega
      have h13j_dvd : 13 ^ j ∣ 3 ^ v - 1 := by
        have : 13 ^ j ∣ d := by rw [hd_eq]; exact dvd_mul_left _ _
        exact this.trans hdvd
      have hj_le : j ≤ padicValNat 13 (3 ^ v - 1) :=
        (padicValNat_dvd_iff_le h3v_ne0).mp h13j_dvd
      have hlte := OMA.Batch22C_H2.lte_upper (by decide : Nat.Prime 13) (by decide) u hu_pos (3 ^ 3)
        (by norm_num) (by decide : 13 ∣ 3 ^ 3 - 1)
      rw [← pow_mul, ← hu] at hlte
      have hv26 : padicValNat 13 (3 ^ 3 - 1) = 1 := by
        have : 3 ^ 3 - 1 = 13 ^ 1 * 2 := by norm_num
        rw [this, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
            padicValNat.eq_zero_of_not_dvd (by decide)]
      have hvu_le : padicValNat 13 u ≤ padicValNat 13 v := by
        rw [hu, padicValNat.mul (by norm_num) hu_pos.ne']
        omega
      have hv13 : padicValNat 13 (13 * v) = 1 + padicValNat 13 v := by
        rw [padicValNat.mul (by norm_num) hv.ne', padicValNat_self]
      exact (padicValNat_dvd_iff_le (by positivity : 13 * v ≠ 0)).mpr (by omega)
  have hcop : Nat.Coprime (11 ^ i) (13 ^ j) := (by decide : Nat.Coprime 11 13).pow i j
  have h11_all : 11 ^ i ∣ 1573 * v := h11.trans ⟨13, by ring⟩
  have h13_all : 13 ^ j ∣ 1573 * v := h13.trans ⟨121, by ring⟩
  exact ⟨i, j, hd_eq, by rw [hd_eq]; exact hcop.mul_dvd_of_dvd_of_dvd h11_all h13_all⟩
