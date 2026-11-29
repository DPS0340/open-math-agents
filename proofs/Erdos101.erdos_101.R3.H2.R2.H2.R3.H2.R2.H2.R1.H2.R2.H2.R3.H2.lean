import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R3
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R1.H2.R2.H2.R3.H2

Credit: @DPS0340
-/

namespace W63P_Erdos101_R3H2R2H2R3H2R2H2R1H2R2H2R3H2

open EuclideanGeometry
open scoped Classical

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

theorem sol : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R3.H2 := by
  intro S D hD
  have hdisj : (D : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint (fun L => (S.filter (· ∈ L)).offDiag) := by
    intro L₁ hL₁ L₂ hL₂ hne
    change Disjoint ((S.filter (· ∈ L₁)).offDiag) ((S.filter (· ∈ L₂)).offDiag)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨hp₁, hq₁, hpq⟩ := Finset.mem_offDiag.mp hx₁
    obtain ⟨hp₂, hq₂, _⟩ := Finset.mem_offDiag.mp hx₂
    obtain ⟨⟨a₁, _, b₁, _, hab₁, rfl⟩, _⟩ := hD L₁ hL₁
    obtain ⟨⟨a₂, _, b₂, _, hab₂, rfl⟩, _⟩ := hD L₂ hL₂
    have e1 := affineSpan_pair_eq_of_mem hab₁ hpq (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hq₁).2
    have e2 := affineSpan_pair_eq_of_mem hab₂ hpq (Finset.mem_filter.mp hp₂).2 (Finset.mem_filter.mp hq₂).2
    exact hne (e1.symm.trans e2)
  have hcard12 : ∀ L ∈ D, ((S.filter (· ∈ L)).offDiag).card = 12 := by
    intro L hL
    have h4 := (hD L hL).2
    have hset : ((S.filter (· ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext x; simp [and_comm]
    have hnc := Set.ncard_coe_finset (S.filter (· ∈ L))
    rw [hset, h4] at hnc
    rw [Finset.offDiag_card, ← hnc]
  have hsub : D.biUnion (fun L => (S.filter (· ∈ L)).offDiag) ⊆ S.offDiag := by
    refine Finset.biUnion_subset.mpr fun L _ => ?_
    intro x hx
    obtain ⟨hp, hq, hpq⟩ := Finset.mem_offDiag.mp hx
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hpq⟩
  have hSoff : S.offDiag.card = S.card * (S.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  calc 12 * D.card = ∑ _L ∈ D, 12 := by simp [mul_comm]
    _ = ∑ L ∈ D, ((S.filter (· ∈ L)).offDiag).card := Finset.sum_congr rfl fun L hL => (hcard12 L hL).symm
    _ = (D.biUnion (fun L => (S.filter (· ∈ L)).offDiag)).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.offDiag.card := Finset.card_le_card hsub
    _ = S.card * (S.card - 1) := hSoff

end W63P_Erdos101_R3H2R2H2R3H2R2H2R1H2R2H2R3H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R3.H2 :=
  W63P_Erdos101_R3H2R2H2R3H2R2H2R1H2R2H2R3H2.sol
