import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R3_H3_R2
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R3.H3.R2.H3

Credit: @DPS0340
-/

namespace W78P_Erdos396_R3H2R1H2R2H3R3H3R2H3

open scoped BigOperators

theorem sol : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R3_H3_R2.H3 := by
  intro k n p m hp hkn hkp hle
  by_cases hex : ∃ i ∈ Finset.range (k + 1), p ∣ n - i
  · obtain ⟨i₀, hi₀, hdi₀⟩ := hex
    have huniq : ∀ j ∈ Finset.range (k + 1), j ≠ i₀ → padicValNat p (n - j) = 0 := by
      intro j hj hne
      apply padicValNat.eq_zero_of_not_dvd
      intro hdj
      have hj' := Finset.mem_range.mp hj
      have hi₀' := Finset.mem_range.mp hi₀
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : (n - j) - (n - i₀) = i₀ - j := by omega
        have hd : p ∣ i₀ - j := hsub ▸ Nat.dvd_sub hdj hdi₀
        have := Nat.le_of_dvd (by omega) hd; omega
      · have hsub : (n - i₀) - (n - j) = j - i₀ := by omega
        have hd : p ∣ j - i₀ := hsub ▸ Nat.dvd_sub hdi₀ hdj
        have := Nat.le_of_dvd (by omega) hd; omega
    rw [Finset.sum_eq_single i₀ (fun j hj hne => huniq j hj hne) (fun h => absurd hi₀ h)]
    exact hle i₀ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀)) hdi₀
  · push Not at hex
    have hz : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) = 0 :=
      Finset.sum_eq_zero fun i hi => padicValNat.eq_zero_of_not_dvd (hex i hi)
    omega

end W78P_Erdos396_R3H2R1H2R2H3R3H3R2H3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R3_H3_R2.H3 :=
  W78P_Erdos396_R3H2R1H2R2H3R3H3R2H3.sol
