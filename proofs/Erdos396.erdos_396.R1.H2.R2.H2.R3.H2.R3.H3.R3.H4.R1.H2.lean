import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R1.H2 := by
  intro B n i p hp hpB hiB hin hfac
  set k := (i + 1).factorization p
  have hi1_pos : i + 1 ≠ 0 := Nat.succ_ne_zero i
  have hni_pos : n - i ≠ 0 := by omega
  have hpk_i : p ^ k ∣ i + 1 := Nat.ordProj_dvd (i + 1) p
  have hi_dvd_B : i + 1 ∣ B.factorial := Nat.dvd_factorial (by omega) hiB
  have hp_dvd_B : p ∣ B.factorial := Nat.dvd_factorial hp.pos hpB
  have hpk1_n1 : p ^ (k + 1) ∣ n + 1 := by
    have h1 : p ^ k * p ∣ B.factorial * B.factorial :=
      Nat.mul_dvd_mul (hpk_i.trans hi_dvd_B) hp_dvd_B
    rw [← pow_succ, ← sq] at h1
    exact h1.trans hfac
  have hpk_n1 : p ^ k ∣ n + 1 := (pow_dvd_pow p (Nat.le_succ k)).trans hpk1_n1
  have hsum : (n - i) + (i + 1) = n + 1 := by omega
  have hpk_ni : p ^ k ∣ n - i := (Nat.dvd_add_left hpk_i).mp (hsum.symm ▸ hpk_n1)
  have hge : k ≤ (n - i).factorization p := (hp.pow_dvd_iff_le_factorization hni_pos).mp hpk_ni
  have hlt : ¬ k + 1 ≤ (n - i).factorization p := by
    intro hle
    have hpk1_ni : p ^ (k + 1) ∣ n - i := (hp.pow_dvd_iff_le_factorization hni_pos).mpr hle
    have hpk1_i : p ^ (k + 1) ∣ i + 1 := (Nat.dvd_add_right hpk1_ni).mp (hsum.symm ▸ hpk1_n1)
    have hle_i : k + 1 ≤ (i + 1).factorization p := (hp.pow_dvd_iff_le_factorization hi1_pos).mp hpk1_i
    omega
  omega
