import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1.H1 := by
  intro k n m hkn hfac hn1 hm i hi
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · exact dvd_zero _
  · have hni_pos : 0 < n - i := by omega
    have hP_pos : 0 < (i + 1) * i.factorial * (k - i).factorial := by positivity
    have hP_dvd_fac : (i + 1) * i.factorial * (k - i).factorial ∣ (k + 1).factorial := by
      have hc := Nat.choose_mul_factorial_mul_factorial (show i + 1 ≤ k + 1 by omega)
      have hsub : k + 1 - (i + 1) = k - i := by omega
      rw [hsub, Nat.factorial_succ] at hc
      refine ⟨(k + 1).choose (i + 1), ?_⟩
      linarith
    have hP_dvd_n1 : (i + 1) * i.factorial * (k - i).factorial ∣ n + 1 :=
      hP_dvd_fac.trans hfac
    have hL_ne : (n - i) * i.factorial * (k - i).factorial ≠ 0 := by positivity
    rw [← Nat.factorization_le_iff_dvd hL_ne hmpos.ne']
    intro p
    by_cases hp : p.Prime
    · have hL_fac : ((n - i) * i.factorial * (k - i).factorial).factorization p =
          (n - i).factorization p + i.factorial.factorization p + (k - i).factorial.factorization p := by
        rw [Nat.factorization_mul (by positivity) (by positivity),
            Nat.factorization_mul hni_pos.ne' (by positivity),
            Finsupp.add_apply, Finsupp.add_apply]
      have hP_fac : ((i + 1) * i.factorial * (k - i).factorial).factorization p =
          (i + 1).factorization p + i.factorial.factorization p + (k - i).factorial.factorization p := by
        rw [Nat.factorization_mul (by positivity) (by positivity),
            Nat.factorization_mul (by positivity) (by positivity),
            Finsupp.add_apply, Finsupp.add_apply]
      have hPn1 : ((i + 1) * i.factorial * (k - i).factorial).factorization p ≤ (n + 1).factorization p :=
        (Nat.factorization_le_iff_dvd hP_pos.ne' (by omega)).mpr hP_dvd_n1 p
      have hn1m : (n + 1).factorization p ≤ m.factorization p :=
        (Nat.factorization_le_iff_dvd (by omega) hmpos.ne').mpr hn1 p
      have hnim : (n - i).factorization p ≤ m.factorization p :=
        (Nat.factorization_le_iff_dvd hni_pos.ne' hmpos.ne').mpr (hm i hi) p
      rw [hP_fac] at hPn1
      rw [hL_fac]
      by_cases hle : (n - i).factorization p ≤ (i + 1).factorization p
      · omega
      · have hgt : (i + 1).factorization p + 1 ≤ (n - i).factorization p := by omega
        have hd_ni : p ^ ((i + 1).factorization p + 1) ∣ n - i :=
          (hp.pow_dvd_iff_le_factorization hni_pos.ne').mpr hgt
        have hnd_i1 : ¬ p ^ ((i + 1).factorization p + 1) ∣ i + 1 := by
          intro hd
          have := (hp.pow_dvd_iff_le_factorization (by omega)).mp hd
          omega
        have hnd_n1 : ¬ p ^ ((i + 1).factorization p + 1) ∣ n + 1 := by
          intro hd
          have hsum : n + 1 = (n - i) + (i + 1) := by omega
          rw [hsum] at hd
          exact hnd_i1 ((Nat.dvd_add_right hd_ni).mp hd)
        have hn1_le : (n + 1).factorization p ≤ (i + 1).factorization p := by
          by_contra hbig
          exact hnd_n1 ((hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega))
        omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
