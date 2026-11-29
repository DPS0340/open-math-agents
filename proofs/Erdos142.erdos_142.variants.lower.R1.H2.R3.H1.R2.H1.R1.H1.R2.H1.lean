import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2.H1 := by
  intro f g hg N
  refine ⟨1 + ∑ k ∈ Finset.Ico 2 N, |f k| / g k, ?_, ?_⟩
  · have hnonneg : 0 ≤ ∑ k ∈ Finset.Ico 2 N, |f k| / g k := by
      refine Finset.sum_nonneg (fun k hk => ?_)
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      exact div_nonneg (abs_nonneg _) (le_of_lt (hg k hk2))
    linarith
  · intro m hm2 hmN
    have hgm : 0 < g m := hg m hm2
    have hmem : m ∈ Finset.Ico 2 N := Finset.mem_Ico.mpr ⟨hm2, hmN⟩
    have hle_sum : |f m| / g m ≤ ∑ k ∈ Finset.Ico 2 N, |f k| / g k :=
      Finset.single_le_sum (fun k hk => div_nonneg (abs_nonneg _) (le_of_lt (hg k (Finset.mem_Ico.mp hk).1))) hmem
    have hfm : f m / g m ≤ 1 + ∑ k ∈ Finset.Ico 2 N, |f k| / g k := by
      have : f m / g m ≤ |f m| / g m := div_le_div_of_nonneg_right (le_abs_self _) (le_of_lt hgm)
      linarith
    exact (div_le_iff₀ hgm).mp hfm
