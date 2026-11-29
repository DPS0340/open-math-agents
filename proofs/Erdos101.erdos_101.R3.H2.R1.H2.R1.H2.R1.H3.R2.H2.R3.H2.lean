import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R2_H2_R3
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R1.H3.R2.H2.R3.H2

Credit: @DPS0340
-/

namespace W53P_Erdos101_R3H2R1H2R1H2R1H3R2H2R3H2

open EuclideanGeometry
open scoped EuclideanGeometry Classical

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

theorem sol : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R2_H2_R3.H2 := by
  classical
  intro V X Y G hdisj hG
  have hex : ∀ L ∈ G, ∃ z : ℝ² × ℝ², z.1 ∈ X ∧ z.2 ∈ Y ∧ line[ℝ, z.1, z.2] = L := by
    intro L hL
    obtain ⟨⟨⟨a, _, b, _, hab, hLeq⟩, _⟩, ⟨x, hxX, hxL⟩, ⟨y, hyY, hyL⟩⟩ := hG L hL
    have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hdisj hxX (h ▸ hyY)
    exact ⟨(x, y), hxX, hyY,
      (affineSpan_pair_eq_of_mem hab hxy (hLeq.symm ▸ hxL) (hLeq.symm ▸ hyL)).trans hLeq⟩
  choose f hfX hfY hfeq using hex
  refine Finset.card_le_card_of_injOn (fun L => if h : L ∈ G then f L h else (0, 0))
    (fun L hL => by
      have hL' : L ∈ G := Finset.mem_coe.mp hL
      simp only [Finset.mem_coe, dif_pos hL', Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hfX L hL', hfY L hL'⟩, (hfeq L hL').symm ▸ hL'⟩)
    (fun L₁ hL₁ L₂ hL₂ heq => by
      have h₁ : L₁ ∈ G := Finset.mem_coe.mp hL₁
      have h₂ : L₂ ∈ G := Finset.mem_coe.mp hL₂
      dsimp only at heq
      rw [dif_pos h₁, dif_pos h₂] at heq
      rw [← hfeq L₁ h₁, ← hfeq L₂ h₂, heq])

end W53P_Erdos101_R3H2R1H2R1H2R1H3R2H2R3H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R2_H2_R3.H2 :=
  W53P_Erdos101_R3H2R1H2R1H2R1H3R2H2R3H2.sol
