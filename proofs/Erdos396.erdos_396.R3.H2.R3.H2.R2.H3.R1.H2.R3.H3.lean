import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R3
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R3.H3 := by
  intro p k n B hp hkp hkn hB
  by_cases hex : ∃ i ∈ range (k + 1), p ∣ n - i
  · obtain ⟨i₀, hi₀, hdvd₀⟩ := hex
    have hzero : ∀ j ∈ range (k + 1), j ≠ i₀ → padicValNat p (n - j) = 0 := by
      intro j hj hne
      apply padicValNat.eq_zero_of_not_dvd
      intro hdvdj
      have hi₀_le : i₀ ≤ k := by rw [Finset.mem_range] at hi₀; omega
      have hj_le : j ≤ k := by rw [Finset.mem_range] at hj; omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdiff : (n - j) - (n - i₀) = i₀ - j := by omega
        have hd : p ∣ i₀ - j := by rw [← hdiff]; exact Nat.dvd_sub hdvdj hdvd₀
        have hpos : 0 < i₀ - j := by omega
        have hle := Nat.le_of_dvd hpos hd
        omega
      · have hdiff : (n - i₀) - (n - j) = j - i₀ := by omega
        have hd : p ∣ j - i₀ := by rw [← hdiff]; exact Nat.dvd_sub hdvd₀ hdvdj
        have hpos : 0 < j - i₀ := by omega
        have hle := Nat.le_of_dvd hpos hd
        omega
    rw [Finset.sum_eq_single i₀ hzero (fun h => absurd hi₀ h)]
    exact hB i₀ (by rw [Finset.mem_range] at hi₀; omega)
  · have hzero : ∀ i ∈ range (k + 1), padicValNat p (n - i) = 0 := fun i hi =>
      padicValNat.eq_zero_of_not_dvd (fun hd => hex ⟨i, hi, hd⟩)
    rw [Finset.sum_eq_zero hzero]
    exact Nat.zero_le B
