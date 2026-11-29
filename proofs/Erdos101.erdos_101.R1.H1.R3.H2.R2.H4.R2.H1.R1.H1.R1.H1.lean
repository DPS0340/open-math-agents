import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H1_R1_H1_R1
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H1.R3.H2.R2.H4.R2.H1.R1.H1.R1.H1

Credit: @DPS0340
-/

namespace W66P_Erdos101_R1H1R3H2R2H4R2H1R1H1R1H1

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

theorem sol : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H1_R1_H1_R1.H1 := by
  classical
  intro S W q hWS hqS hqW hW
  dsimp only
  let P : Finset (AffineSubspace ℝ ℝ²) := W.image (fun p => line[ℝ, q, p])
  let X : Finset ℝ² := (S \ W).filter (fun s => s ≠ q ∧ line[ℝ, q, s] ∈ P)
  have hline_uniq : ∀ s ∈ S, s ≠ q → ∀ L ∈ P, s ∈ L → line[ℝ, q, s] = L := by
    intro s _ hsq L hLP hsL
    obtain ⟨p, hpW, rfl⟩ := Finset.mem_image.mp hLP
    have hqp : q ≠ p := fun h => hqW (h ▸ hpW)
    exact affineSpan_pair_eq_of_mem hqp hsq.symm (left_mem_affineSpan_pair ℝ q p) hsL
  have hL_card4 : ∀ L ∈ P, (S.filter (fun s => s ∈ L)).card = 4 := by
    intro L hLP
    obtain ⟨p, hpW, rfl⟩ := Finset.mem_image.mp hLP
    have h4 := hW p hpW
    have hnc : ((S : Set ℝ²) ∩ (line[ℝ, q, p] : Set ℝ²)).ncard = 4 := Set.inter_comm _ _ ▸ h4.2
    have hcoe : ((S.filter (fun s => s ∈ line[ℝ, q, p]) : Finset ℝ²) : Set ℝ²) =
        (S : Set ℝ²) ∩ (line[ℝ, q, p] : Set ℝ²) := by
      ext s; simp
    rw [← Set.ncard_coe_finset, hcoe, hnc]
  let U : Finset ℝ² := (S.erase q).filter (fun s => line[ℝ, q, s] ∈ P)
  have hU_union : U = X ∪ W := by
    ext s
    simp only [U, X, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hsq, hsS⟩, hsP⟩
      by_cases hsW : s ∈ W
      · exact Or.inr hsW
      · exact Or.inl ⟨⟨hsS, hsW⟩, hsq, hsP⟩
    · rintro (⟨⟨hsS, _⟩, hsq, hsP⟩ | hsW)
      · exact ⟨⟨hsq, hsS⟩, hsP⟩
      · exact ⟨⟨fun h => hqW (h ▸ hsW), hWS hsW⟩, Finset.mem_image_of_mem _ hsW⟩
  have hXW_disj : Disjoint X W := by
    rw [Finset.disjoint_left]
    intro s hsX hsW
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hsX).1).2 hsW
  have hU_card : U.card = 3 * P.card := by
    have hmaps : (U : Set ℝ²).MapsTo (fun s => line[ℝ, q, s]) P := fun s hs =>
      Finset.mem_coe.mpr (Finset.mem_filter.mp hs).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ L ∈ P, (U.filter (fun s => line[ℝ, q, s] = L)).card = 3 := by
      intro L hLP
      have heq : U.filter (fun s => line[ℝ, q, s] = L) = (S.filter (fun s => s ∈ L)).erase q := by
        ext s
        simp only [U, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨⟨hsq, hsS⟩, _⟩, rfl⟩
          exact ⟨hsq, hsS, right_mem_affineSpan_pair ℝ q s⟩
        · rintro ⟨hsq, hsS, hsL⟩
          have hL := hline_uniq s hsS hsq L hLP hsL
          exact ⟨⟨⟨hsq, hsS⟩, hL ▸ hLP⟩, hL⟩
      rw [heq, Finset.card_erase_of_mem, hL_card4 L hLP]
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hLP
      exact Finset.mem_filter.mpr ⟨hqS, left_mem_affineSpan_pair ℝ q p⟩
    rw [Finset.sum_congr rfl hfib]; simp [mul_comm]
  have hXW_eq : X.card + W.card = 3 * P.card := by
    rw [← Finset.card_union_of_disjoint hXW_disj, ← hU_union, hU_card]
  refine ⟨hXW_eq, ?_⟩
  by_cases hle : ∀ L ∈ P, (W.filter (fun p => p ∈ L)).card ≤ 2
  · left
    have hmaps : (W : Set ℝ²).MapsTo (fun p => line[ℝ, q, p]) P := fun p hp =>
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hp)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ L ∈ P, (W.filter (fun p => line[ℝ, q, p] = L)).card
        = ∑ L ∈ P, (W.filter (fun p => p ∈ L)).card := Finset.sum_congr rfl fun L hLP => congrArg Finset.card (by
          ext p; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hpW, rfl⟩; exact ⟨hpW, right_mem_affineSpan_pair ℝ q p⟩
          · rintro ⟨hpW, hpL⟩; exact ⟨hpW, hline_uniq p (hWS hpW) (fun h => hqW (h ▸ hpW)) L hLP hpL⟩)
      _ ≤ ∑ _L ∈ P, 2 := Finset.sum_le_sum hle
      _ = 2 * P.card := by simp [mul_comm]
  · right
    push Not at hle
    obtain ⟨L, hLP, hgt⟩ := hle
    refine ⟨L, hLP, ?_⟩
    have hsub : W.filter (fun p => p ∈ L) ⊆ (S.filter (fun s => s ∈ L)).erase q := by
      intro p hp
      obtain ⟨hpW, hpL⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_erase.mpr ⟨fun h => hqW (h ▸ hpW), Finset.mem_filter.mpr ⟨hWS hpW, hpL⟩⟩
    have hle3 : (W.filter (fun p => p ∈ L)).card ≤ 3 := by
      have hc := Finset.card_le_card hsub
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hLP
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hqS, left_mem_affineSpan_pair ℝ q r⟩), hL_card4 _ hLP] at hc
      omega
    omega

end W66P_Erdos101_R1H1R3H2R2H4R2H1R1H1R1H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H1_R1_H1_R1.H1 :=
  W66P_Erdos101_R1H1R3H2R2H4R2H1R1H1R1H1.sol
