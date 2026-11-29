import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R1_H2_R1
import Mathlib

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R1_H2_R1.H2 := by
  intro S
  let badT : Finset ℝ :=
    (S.offDiag.filter (fun pq => pq.1 1 ≠ pq.2 1)).image
      (fun pq => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset badT
  have htinj : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 + t * p 1 ≠ q 0 + t * q 1 := by
    intro p hp q hq hpq heq
    by_cases h1 : p 1 = q 1
    · rw [h1] at heq
      have h0 : p 0 = q 0 := by linarith
      apply hpq
      ext i
      fin_cases i
      · exact h0
      · exact h1
    · have hmem : (p, q) ∈ S.offDiag.filter (fun pq => pq.1 1 ≠ pq.2 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, h1⟩
      have hsub : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
      have hteq : t = (q 0 - p 0) / (p 1 - q 1) := by
        rw [eq_div_iff hsub]
        linarith
      exact ht (hteq ▸ Finset.mem_image_of_mem _ hmem)
  let u : ℝ² → ℝ := fun p => p 0 + t * p 1
  let badS : Finset ℝ :=
    S.offDiag.image (fun pq => (pq.2 1 - pq.1 1) / (u pq.1 - u pq.2))
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset badS
  refine ⟨t, s, fun p hp q hq hpq => ⟨htinj p hp q hq hpq, ?_⟩⟩
  intro heq
  have hsub : u p - u q ≠ 0 := sub_ne_zero.mpr (htinj p hp q hq hpq)
  have hseq : s = (q 1 - p 1) / (u p - u q) := by
    rw [eq_div_iff hsub]
    dsimp [u]
    linarith
  have hmem : (p, q) ∈ S.offDiag := Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩
  exact hs (hseq ▸ Finset.mem_image_of_mem _ hmem)
