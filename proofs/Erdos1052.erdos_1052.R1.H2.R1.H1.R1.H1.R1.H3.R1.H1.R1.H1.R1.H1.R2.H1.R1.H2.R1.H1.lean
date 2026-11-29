import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1
import Mathlib

namespace OMA.Batch23_H1

private lemma zmod_neg_one_ne_one {l : ℕ} (hl : 2 < l) : (-1 : ZMod l) ≠ 1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod l) = 0 := by
    push_cast
    linear_combination -h
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := Nat.le_of_dvd (by norm_num) h2
  omega

private lemma pow_mod_five_of_mod_four {v : ℕ} (hv : v % 4 = 1) : 3 ^ v % 5 = 3 := by
  have h1 : v = 4 * (v / 4) + 1 := by omega
  rw [h1, pow_add, pow_mul]
  have h81 : 3 ^ 4 ≡ 1 [MOD 5] := by decide
  have hpow : (3 ^ 4) ^ (v / 4) ≡ 1 ^ (v / 4) [MOD 5] := h81.pow (v / 4)
  rw [one_pow] at hpow
  have hmul : (3 ^ 4) ^ (v / 4) * 3 ^ 1 ≡ 1 * 3 ^ 1 [MOD 5] := hpow.mul_right (3 ^ 1)
  simpa [Nat.ModEq] using hmul

private lemma eight_dvd_nine_pow_sub_one (w : ℕ) : 8 ∣ 9 ^ w - 1 := by
  have h1 : 9 ≡ 1 [MOD 8] := by decide
  have h2 : 9 ^ w ≡ 1 ^ w [MOD 8] := h1.pow w
  rw [one_pow] at h2
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow w 9 (by norm_num))).mp h2.symm

end OMA.Batch23_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro l e hl hl3 he4 ⟨i, j, hij⟩ hdvd
  haveI : Fact l.Prime := ⟨hl⟩
  have hl_odd : l % 2 = 1 := by
    have := hl.eq_two_or_odd
    omega
  have h3e_zero : ((1 + 3 ^ e : ℕ) : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have h3e : (3 : ZMod l) ^ e = -1 := by
    push_cast at h3e_zero
    linear_combination h3e_zero
  have hm_eq : e = 2 * (e / 2) := by omega
  have hsq_neg1 : IsSquare (-1 : ZMod l) := by
    refine ⟨(3 : ZMod l) ^ (e / 2), ?_⟩
    rw [← pow_two, ← pow_mul, mul_comm, ← hm_eq, h3e]
  have hl4_ne3 : l % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := l)).mp hsq_neg1
  have hl4 : l % 4 = 1 := by omega
  have hi1 : i = 1 := by
    by_cases hi0 : i = 0
    · rw [hi0, pow_zero, one_mul] at hij
      have hodd : (3 ^ j) % 2 = 1 := by
        have h : 3 ≡ 1 [MOD 2] := by decide
        simpa [Nat.ModEq] using h.pow j
      omega
    · by_cases hi2 : 2 ≤ i
      · have h4 : 4 ∣ 2 ^ i := by
          have : 2 ^ 2 ∣ 2 ^ i := pow_dvd_pow 2 hi2
          simpa using this
        have h4l : 4 ∣ l + 1 := by
          rw [hij]
          exact h4.trans (dvd_mul_right _ _)
        omega
      · omega
  rw [hi1, pow_one] at hij
  have hj_pos : 0 < j := by
    by_contra hj0
    have hjz : j = 0 := by omega
    rw [hjz, pow_zero, mul_one] at hij
    omega
  have hl_shape : l = 2 * 3 ^ j - 1 := by omega
  set ord := orderOf (3 : ZMod l)
  have h3_ne0 : (3 : ZMod l) ≠ 0 := by
    intro h0
    rw [show (3 : ZMod l) = ((3 : ℕ) : ZMod l) by norm_num, ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd (by norm_num) h0
    omega
  have h3_2e : (3 : ZMod l) ^ (2 * e) = 1 := by
    rw [mul_comm, pow_mul, h3e]
    norm_num
  have hord_dvd_2e : ord ∣ 2 * e := orderOf_dvd_of_pow_eq_one h3_2e
  have hord_ndvd_e : ¬ ord ∣ e := by
    intro h
    have h1 : (3 : ZMod l) ^ e = 1 := orderOf_dvd_iff_pow_eq_one.mp h
    rw [h3e] at h1
    exact OMA.Batch23_H1.zmod_neg_one_ne_one (by omega) h1
  have hord_pos : 0 < ord :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨l - 1, by omega, ZMod.pow_card_sub_one_eq_one h3_ne0⟩)
  set m := e / 2
  have hm_odd : Odd m := ⟨e / 4, by omega⟩
  have h4_dvd_ord : 4 ∣ ord := by
    have h4m : ord ∣ 4 * m := by
      have : 2 * e = 4 * m := by omega
      rwa [← this]
    have h2m : ¬ ord ∣ 2 * m := by
      have : e = 2 * m := by omega
      rwa [← this]
    by_contra h4n
    have h2_or : ord % 4 = 1 ∨ ord % 4 = 2 ∨ ord % 4 = 3 := by omega
    rcases h2_or with h1 | h2 | h3
    · have hcop : Nat.Coprime ord 4 := by
        rw [Nat.coprime_comm]
        have : Nat.Coprime 2 ord := Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by omega)
        simpa using this.pow_left 2
      exact h2m ((hcop.dvd_of_dvd_mul_left h4m).trans (dvd_mul_left m 2))
    · obtain ⟨u, hu⟩ : ∃ u, ord = 2 * u := ⟨ord / 2, by omega⟩
      have h4m' : 2 * u ∣ 2 * (2 * m) := by
        rw [← hu]
        have : 2 * (2 * m) = 4 * m := by ring
        rwa [this]
      have h2u : u ∣ 2 * m := Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 2) h4m'
      have hcop : Nat.Coprime u 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by omega)).symm
      exact h2m (by rw [hu]; exact Nat.mul_dvd_mul_left 2 (hcop.dvd_of_dvd_mul_left h2u))
    · have hcop : Nat.Coprime ord 4 := by
        rw [Nat.coprime_comm]
        have : Nat.Coprime 2 ord := Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by omega)
        simpa using this.pow_left 2
      exact h2m ((hcop.dvd_of_dvd_mul_left h4m).trans (dvd_mul_left m 2))
  set d := ord / 4
  have hord_eq : ord = 4 * d := by omega
  have hd_dvd_m : d ∣ m := by
    have h4m : 4 * d ∣ 4 * m := by rw [← hord_eq]; convert hord_dvd_2e using 1; omega
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 4) h4m
  have hd_odd : Odd d := by
    rcases hd_dvd_m with ⟨t, ht⟩
    rcases hm_odd with ⟨k, hk⟩
    have : d % 2 = 1 := by
      by_contra h
      have : 2 ∣ m := (by omega : 2 ∣ d).trans ⟨t, ht⟩
      omega
    exact ⟨d / 2, by omega⟩
  have hd_dvd_e : d ∣ e := hd_dvd_m.trans ⟨2, by omega⟩
  have hord_dvd_l1 : ord ∣ l - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h3_ne0)
  have hd_dvd_ord : d ∣ ord := ⟨4, by omega⟩
  have hd_dvd_l1 : d ∣ l - 1 := hd_dvd_ord.trans hord_dvd_l1
  have hd_dvd_3j : d ∣ 3 ^ j - 1 := by
    have h1 : 2 * (2 * d) ∣ 2 * (3 ^ j - 1) := by
      have h3p : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by norm_num)
      have hl1 : l - 1 = 2 * (3 ^ j - 1) := by omega
      have h4eq : 2 * (2 * d) = ord := by omega
      rwa [h4eq, ← hl1]
    have h2 : 2 * d ∣ 3 ^ j - 1 := Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 2) h1
    exact (dvd_mul_left d 2).trans h2
  have hl_mod3 : l % 3 = 2 := by
    have h3 : 3 ∣ 3 ^ j := dvd_pow_self 3 hj_pos.ne'
    omega
  have hleg : legendreSym l 3 = -1 := by
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hqr := legendreSym.quadratic_reciprocity (p := l) (q := 3) (by omega) (by decide) (by omega)
    have h3l : legendreSym 3 (l : ℤ) = -1 := by
      rw [legendreSym.mod 3 (l : ℤ)]
      have hmod : (l : ℤ) % ((3 : ℕ) : ℤ) = 2 := by omega
      rw [hmod, legendreSym.at_two (by decide)]
      decide
    have hsq1 : (-1 : ℤ) ^ (l / 2 * (3 / 2)) = 1 := by
      have hev : Even (l / 2 * (3 / 2)) := ⟨l / 4, by omega⟩
      exact hev.neg_one_pow
    rw [hsq1, h3l] at hqr
    have hqr' : -1 * legendreSym l 3 = 1 := by simpa using hqr
    linarith
  have h3_half : (3 : ZMod l) ^ ((l - 1) / 2) = -1 := by
    have he := legendreSym.eq_pow l 3
    rw [hleg] at he
    have hdiv : l / 2 = (l - 1) / 2 := by omega
    rw [hdiv] at he
    simpa using he.symm
  have hj_odd : Odd j := by
    by_contra hj_not
    have hj_ev : j % 2 = 0 := by
      by_contra h
      exact hj_not ⟨j / 2, by omega⟩
    set w := j / 2
    have hjw : j = 2 * w := by omega
    have h8 : 8 ∣ 3 ^ j - 1 := by
      rw [hjw, pow_mul]
      simpa using OMA.Batch23_H1.eight_dvd_nine_pow_sub_one w
    have h3p : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by norm_num)
    have h16 : 16 ∣ l - 1 := by
      have hl1 : l - 1 = 2 * (3 ^ j - 1) := by omega
      rw [hl1]
      rcases h8 with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    have h8_half : 8 ∣ (l - 1) / 2 := by
      rcases h16 with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    have hord_dvd_half : ord ∣ (l - 1) / 2 := by
      rw [hord_eq]
      have hd_half : d ∣ (l - 1) / 2 := by
        have h2d : 2 * d ∣ (l - 1) / 2 := by
          have : 2 * (2 * d) ∣ 2 * ((l - 1) / 2) := by
            have : 2 * ((l - 1) / 2) = l - 1 := by omega
            rw [this]; convert hord_dvd_l1 using 1; omega
          exact Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 2) this
        exact (dvd_mul_left d 2).trans h2d
      have h4_half : 4 ∣ (l - 1) / 2 := (by decide : 4 ∣ 8).trans h8_half
      have hcop : Nat.Coprime 4 d := by
        have h2d : Nat.Coprime 2 d := Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by
          rcases hd_odd with ⟨k, hk⟩; omega)
        simpa using h2d.pow_left 2
      exact hcop.mul_dvd_of_dvd_of_dvd h4_half hd_half
    have h1 : (3 : ZMod l) ^ ((l - 1) / 2) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_half
    rw [h3_half] at h1
    exact OMA.Batch23_H1.zmod_neg_one_ne_one (by omega) h1
  have hj_res : j = 1 ∨ j % 4 = 3 := by
    have hj2 : j % 2 = 1 := by rcases hj_odd with ⟨k, hk⟩; omega
    by_cases h1 : j = 1
    · left; exact h1
    · right
      by_contra hne3
      have hj4 : j % 4 = 1 := by omega
      have h5 : 5 ∣ l := by
        have h35 := OMA.Batch23_H1.pow_mod_five_of_mod_four hj4
        have h3p : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by norm_num)
        omega
      rcases hl.eq_one_or_self_of_dvd 5 h5 with h51 | h5l
      · omega
      · have h3j3 : 3 ^ j = 3 := by omega
        have hge : 3 ^ 2 ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hge; omega
  have hd_pos : 0 < d := by omega
  have h3_2d : (3 : ZMod l) ^ (2 * d) = -1 := by
    have hsq : ((3 : ZMod l) ^ (2 * d)) ^ 2 = 1 := by
      rw [← pow_mul, show 2 * d * 2 = ord by omega]
      exact pow_orderOf_eq_one _
    have hne1 : (3 : ZMod l) ^ (2 * d) ≠ 1 := by
      intro h1
      have hdvd_ord := orderOf_dvd_of_pow_eq_one h1
      have := Nat.le_of_dvd (by omega) hdvd_ord
      omega
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exact False.elim (hne1 h1)
    · exact hm1
  have hsq_bd : j * j ≤ 2 * d := by
    by_cases hj1 : j = 1
    · rw [hj1]; omega
    · by_contra hlt
      have hlt' : 2 * d < j * j := by omega
      set q := (2 * d) / j
      set r := (2 * d) % j
      have hqr : 2 * d = q * j + r := by
        have hdm := Nat.div_add_mod (2 * d) j
        dsimp [q, r]
        rw [Nat.mul_comm (2 * d / j) j]
        exact hdm.symm
      have hr_lt : r < j := Nat.mod_lt _ hj_pos
      have hq_lt : q < j := by
        by_contra hqge
        have : j * j ≤ q * j := Nat.mul_le_mul_right j (by omega)
        omega
      have h23 : (2 : ZMod l) * (3 : ZMod l) ^ j = 1 := by
        have h0 : ((2 * 3 ^ j : ℕ) : ZMod l) = ((l + 1 : ℕ) : ZMod l) := by rw [hij]
        push_cast at h0
        simpa [ZMod.natCast_self] using h0
      have hzero : ((3 ^ r + 2 ^ q : ℕ) : ZMod l) = 0 := by
        have hmul : (2 : ZMod l) ^ q * ((3 : ZMod l) ^ (2 * d) + 1) = 0 := by
          rw [h3_2d]; ring
        have heq : (2 : ZMod l) ^ q * ((3 : ZMod l) ^ (2 * d) + 1) =
            ((3 ^ r + 2 ^ q : ℕ) : ZMod l) := by
          rw [hqr, pow_add, mul_comm q j, pow_mul, mul_add, ← mul_assoc, ← mul_pow, h23, one_pow, one_mul, mul_one]
          push_cast; ring
        rw [← heq]; exact hmul
      have hldvd : l ∣ 3 ^ r + 2 ^ q := (ZMod.natCast_eq_zero_iff _ _).mp hzero
      have hle : l ≤ 3 ^ r + 2 ^ q := Nat.le_of_dvd (by positivity) hldvd
      have hr_le : 3 ^ r ≤ 3 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hq_le : 2 ^ q ≤ 3 ^ (j - 1) :=
        (Nat.pow_le_pow_right (by norm_num) (by omega : q ≤ j - 1)).trans
          (Nat.pow_le_pow_left (by norm_num : 2 ≤ 3) (j - 1))
      have h3j_eq : 3 ^ j = 3 * 3 ^ (j - 1) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ, mul_comm]
      have h3m_pos : 1 ≤ 3 ^ (j - 1) := Nat.one_le_pow _ 3 (by norm_num)
      omega
  exact ⟨j, d, hj_pos, hj_odd, hj_res, hl_shape, hd_odd, hd_dvd_e, hd_dvd_l1, hd_dvd_3j, hsq_bd⟩
