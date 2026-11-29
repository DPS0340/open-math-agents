import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R1.H2.R2.H2.R2.H3

Credit: @DPS0340
-/

namespace W61P_Erdos101_R3H2R2H2R3H2R2H2R1H2R2H2R2H3

open EuclideanGeometry
open scoped BigOperators Classical

theorem sol : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R2.H3 := by
  classical
  intro δ hδ n S A hSn hsum hdeg hA
  let H := S.filter (fun p => 2 * δ * (n : ℝ) ≤ ((A.filter (fun L => p ∈ L)).card : ℝ))
  have hsum_r : ∑ p ∈ S, ((A.filter (fun L => p ∈ L)).card : ℝ) = 4 * (A.card : ℝ) := by
    exact_mod_cast hsum
  have hSn_r : (S.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hSn
  have hlow_sum : ∑ p ∈ S \ H, ((A.filter (fun L => p ∈ L)).card : ℝ) ≤ 2 * δ * (n : ℝ) ^ 2 := by
    have h1 : ∑ p ∈ S \ H, ((A.filter (fun L => p ∈ L)).card : ℝ) ≤
        ∑ _p ∈ S \ H, (2 * δ * (n : ℝ)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpS : p ∈ S := (Finset.mem_sdiff.mp hp).1
      have hpH : p ∉ H := (Finset.mem_sdiff.mp hp).2
      have hlt : ((A.filter (fun L => p ∈ L)).card : ℝ) < 2 * δ * (n : ℝ) := by
        by_contra hge
        push_neg at hge
        exact hpH (Finset.mem_filter.mpr ⟨hpS, hge⟩)
      exact hlt.le
    have h2 : ((S \ H).card : ℝ) ≤ (n : ℝ) :=
      (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans hSn_r
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * δ * (n : ℝ))]
  have hHS : H ⊆ S := Finset.filter_subset _ S
  have hsplit := Finset.sum_sdiff (f := fun p => ((A.filter (fun L => p ∈ L)).card : ℝ)) hHS
  have hH_sum : 2 * δ * (n : ℝ) ^ 2 ≤ ∑ p ∈ H, ((A.filter (fun L => p ∈ L)).card : ℝ) := by
    dsimp only [H] at hsplit hlow_sum ⊢
    linarith
  refine ⟨?_, hH_sum⟩
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hH_ub : ∑ p ∈ H, ((A.filter (fun L => p ∈ L)).card : ℝ) ≤ (H.card : ℝ) * (n : ℝ) := by
      calc ∑ p ∈ H, ((A.filter (fun L => p ∈ L)).card : ℝ)
          ≤ ∑ _p ∈ H, (n : ℝ) := Finset.sum_le_sum fun p hp =>
            (Nat.cast_le.mpr (hdeg p (Finset.mem_filter.mp hp).1)).trans hSn_r
        _ = (H.card : ℝ) * (n : ℝ) := by simp
    nlinarith

end W61P_Erdos101_R3H2R2H2R3H2R2H2R1H2R2H2R2H3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R2.H3 :=
  W61P_Erdos101_R3H2R2H2R3H2R2H2R1H2R2H2R2H3.sol
