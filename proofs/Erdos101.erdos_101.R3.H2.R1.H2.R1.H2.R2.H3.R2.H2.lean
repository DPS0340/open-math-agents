import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2_H3_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R2.H3.R2.H2

Credit: @DPS0340
-/

namespace W42P_Erdos101_R3H2R1H2R1H2R2H3R2H2

open EuclideanGeometry
open scoped BigOperators Classical

private lemma affineSpan_pair_eq_of_mem {a b p q : ℝ²} (hab : a ≠ b) (hpq : p ≠ q)
    (hp : p ∈ affineSpan ℝ {a, b}) (hq : q ∈ affineSpan ℝ {a, b}) :
    affineSpan ℝ {p, q} = affineSpan ℝ {a, b} := by
  obtain ⟨t₁, ht₁⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  obtain ⟨t₂, ht₂⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
  have ht12 : t₁ ≠ t₂ := by rintro rfl; exact hpq (ht₁.symm.trans ht₂)
  have htne : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr ht12.symm
  apply SetLike.coe_injective
  ext u
  simp only [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨t₁ + s * (t₂ - t₁), ?_⟩
    rw [← ht₁, ← ht₂]
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · rintro ⟨t, rfl⟩
    refine ⟨(t - t₁) / (t₂ - t₁), ?_⟩
    rw [← ht₁, ← ht₂]
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hdiv : (t - t₁) / (t₂ - t₁) * (t₂ - t₁) = t - t₁ := div_mul_cancel₀ _ htne
    linear_combination (b i - a i) * hdiv

private lemma card_anchor_lines_le (V B : Finset ℝ²) (G : Finset (AffineSubspace ℝ ℝ²))
    (hG : ∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    (G.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * V.card := by
  classical
  have hcov : G.filter (fun L => ∃ b ∈ B, b ∈ L) ⊆ B.biUnion (fun b => G.filter (fun L => b ∈ L)) := by
    intro L hL
    obtain ⟨hLG, b, hbB, hbL⟩ := Finset.mem_filter.mp hL
    exact Finset.mem_biUnion.mpr ⟨b, hbB, Finset.mem_filter.mpr ⟨hLG, hbL⟩⟩
  have hdeg : ∀ b ∈ B, (G.filter (fun L => b ∈ L)).card ≤ V.card := by
    intro b _
    have hsub : G.filter (fun L => b ∈ L) ⊆ V.image (fun q => affineSpan ℝ ({b, q} : Set ℝ²)) := by
      intro L hL
      obtain ⟨hLG, hbL⟩ := Finset.mem_filter.mp hL
      have hcoe : ((V.filter (fun r => r ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (V : Set ℝ²) := by
        ext r; simp [and_comm]
      have hcard4 : (V.filter (fun r => r ∈ L)).card = 4 := by
        rw [← Set.ncard_coe_finset, hcoe]; exact (hG L hLG).2
      have hne : ((V.filter (fun r => r ∈ L)).erase b).Nonempty := by
        apply Finset.card_pos.mp
        by_cases hbV : b ∈ V.filter (fun r => r ∈ L)
        · rw [Finset.card_erase_of_mem hbV, hcard4]; omega
        · rw [Finset.erase_eq_of_notMem hbV, hcard4]; omega
      obtain ⟨q, hq⟩ := hne
      obtain ⟨hqb, hqVL⟩ := Finset.mem_erase.mp hq
      obtain ⟨hqV, hqL⟩ := Finset.mem_filter.mp hqVL
      obtain ⟨⟨a, _, c, _, hac, hLeq⟩, _⟩ := hG L hLG
      have heq : affineSpan ℝ ({b, q} : Set ℝ²) = L :=
        (affineSpan_pair_eq_of_mem hac (Ne.symm hqb) (hLeq.symm ▸ hbL) (hLeq.symm ▸ hqL)).trans hLeq
      exact Finset.mem_image.mpr ⟨q, hqV, heq⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  calc (G.filter (fun L => ∃ b ∈ B, b ∈ L)).card
      ≤ (B.biUnion (fun b => G.filter (fun L => b ∈ L))).card := Finset.card_le_card hcov
    _ ≤ ∑ b ∈ B, (G.filter (fun L => b ∈ L)).card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ B, V.card := Finset.sum_le_sum hdeg
    _ = B.card * V.card := by simp

theorem sol : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2_H3_R2.H2 := by
  intro V B G hG
  exact card_anchor_lines_le V B G hG

end W42P_Erdos101_R3H2R1H2R1H2R2H3R2H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2_H3_R2.H2 :=
  W42P_Erdos101_R3H2R1H2R1H2R2H3R2H2.sol
