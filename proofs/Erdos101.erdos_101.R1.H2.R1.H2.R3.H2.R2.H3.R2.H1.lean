import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R2_H3_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H2.R1.H2.R3.H2.R2.H3.R2.H1

Credit: @DPS0340
-/

namespace W16P_Erdos101_R1H2R1H2R3H2R2H3R2H1

open EuclideanGeometry Finset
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

theorem sol : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R2_H3_R2.H1 := by
  intro T U V hUT hVT hdisj hnc z hzT
  let P := (U ×ˢ V).filter (fun p => z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ line[ℝ, p.1, p.2])
  have hsum : P.card = ∑ u ∈ U, (V.filter (fun v => z ≠ u ∧ z ≠ v ∧ z ∈ line[ℝ, u, v])).card := by
    dsimp only [P]
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  rw [hsum]
  calc ∑ u ∈ U, (V.filter (fun v => z ≠ u ∧ z ≠ v ∧ z ∈ line[ℝ, u, v])).card
      ≤ ∑ _u ∈ U, 2 := by
        refine Finset.sum_le_sum fun u huU => ?_
        by_cases hzu : z = u
        · have hempty : V.filter (fun v => z ≠ u ∧ z ≠ v ∧ z ∈ line[ℝ, u, v]) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun _ _ h => h.1 hzu
          rw [hempty, Finset.card_empty]
          exact Nat.zero_le 2
        · set Q := V.filter (fun v => z ≠ u ∧ z ≠ v ∧ z ∈ line[ℝ, u, v])
          by_contra hgt
          have h3 : 3 ≤ Q.card := by omega
          obtain ⟨T3, hT3_sub, hT3_card⟩ := Finset.exists_subset_card_eq h3
          let T5 := insert z (insert u T3)
          have hu_not_V : u ∉ V := Finset.disjoint_left.mp hdisj huU
          have hz_not : z ∉ T3 := fun h => (Finset.mem_filter.mp (hT3_sub h)).2.2.1 rfl
          have hu_not : u ∉ T3 := fun h => hu_not_V (Finset.mem_filter.mp (hT3_sub h)).1
          have hT5_card : T5.card = 5 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hu_not, hT3_card]
            intro h; rcases Finset.mem_insert.mp h with h1 | h2
            · exact hzu h1
            · exact hz_not h2
          have hT5_sub : (T5 : Set ℝ²) ⊆ (T : Set ℝ²) := by
            intro x hx
            simp only [Finset.mem_coe, T5, Finset.mem_insert] at hx
            rcases hx with rfl | rfl | hx3
            · exact hzT
            · exact hUT huU
            · exact hVT (Finset.mem_filter.mp (hT3_sub hx3)).1
          have hT5_col : Collinear ℝ (T5 : Set ℝ²) := by
            rw [collinear_iff_exists_forall_eq_smul_vadd]
            refine ⟨z, u -ᵥ z, fun x hx => ?_⟩
            have hxL : x ∈ line[ℝ, z, u] := by
              simp only [Finset.mem_coe, T5, Finset.mem_insert] at hx
              rcases hx with hxz | hxu | hx3
              · rw [hxz]; exact left_mem_affineSpan_pair ℝ z u
              · rw [hxu]; exact right_mem_affineSpan_pair ℝ z u
              · obtain ⟨hxV, _, hzx, hzin⟩ := Finset.mem_filter.mp (hT3_sub hx3)
                have hux : u ≠ x := fun h => hu_not_V (h ▸ hxV)
                have hline := affineSpan_pair_eq_of_mem hux hzu hzin (left_mem_affineSpan_pair ℝ u x)
                rw [hline]
                exact right_mem_affineSpan_pair ℝ u x
            obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hxL
            exact ⟨t, rfl⟩
          exact hnc (T5 : Set ℝ²) hT5_sub T5.finite_toSet (by rw [Set.ncard_coe_finset, hT5_card]) hT5_col
    _ = 2 * U.card := by simp [mul_comm]

end W16P_Erdos101_R1H2R1H2R3H2R2H3R2H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R2_H3_R2.H1 :=
  W16P_Erdos101_R1H2R1H2R3H2R2H3R2H1.sol
