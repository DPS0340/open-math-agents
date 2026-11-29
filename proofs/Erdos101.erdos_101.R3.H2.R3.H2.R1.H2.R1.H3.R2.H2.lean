import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1_H3_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R3.H2.R3.H2.R1.H2.R1.H3.R2.H2

Credit: @DPS0340
-/

namespace W80P_Erdos101_R3H2R3H2R1H2R1H3R2H2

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

theorem sol : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1_H3_R2.H2 := by
  classical
  intro T
  let S := (T.powersetCard 3).filter (fun s : Finset ℝ² =>
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x 0 - (3 : ℝ) * x 1 = y 0 - (3 : ℝ) * y 1 ∧
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))
  let F := (T ×ˢ T).filter (fun p => p.1 ≠ p.2 ∧ p.1 0 - (3 : ℝ) * p.1 1 = p.2 0 - (3 : ℝ) * p.2 1 ∧
    line[ℝ, p.1, p.2] ∈ linesWithPointsFor 4 (T : Set ℝ²))
  have hS_sub : S ⊆ (F ×ˢ T).image (fun q => ({q.1.1, q.1.2, q.2} : Finset ℝ²)) := by
    intro s hs
    obtain ⟨hsP, x, hxs, y, hys, hxy, hslope, hline⟩ := Finset.mem_filter.mp hs
    obtain ⟨hsT, hscard⟩ := Finset.mem_powersetCard.mp hsP
    have hrem : (s \ {x, y}).Nonempty := by
      have h2 : ({x, y} : Finset ℝ²).card = 2 := Finset.card_pair hxy
      have hsub2 : ({x, y} : Finset ℝ²) ⊆ s := Finset.insert_subset_iff.mpr ⟨hxs, Finset.singleton_subset_iff.mpr hys⟩
      have hsc : (s \ {x, y}).card = 1 := by
        have := Finset.card_sdiff_add_card_eq_card hsub2; omega
      exact Finset.card_pos.mp (by omega)
    obtain ⟨z, hz⟩ := hrem
    obtain ⟨hzs, hznxy⟩ := Finset.mem_sdiff.mp hz
    have hzx : z ≠ x := fun h => hznxy (by simp [h])
    have hzy : z ≠ y := fun h => hznxy (by simp [h])
    have hseq : ({x, y, z} : Finset ℝ²) = s := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      · rw [hscard, Finset.card_insert_of_notMem (by simp [hxy, hzx.symm]),
          Finset.card_insert_of_notMem (by simp [hzy.symm]), Finset.card_singleton]
    refine Finset.mem_image.mpr ⟨((x, y), z), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsT hxs, hsT hys⟩, hxy, hslope, hline⟩, hsT hzs⟩, hseq⟩
  have hF_le : F.card ≤ 4 * T.card := by
    have hmaps : (F : Set (ℝ² × ℝ²)).MapsTo Prod.fst T := fun p hp =>
      Finset.mem_coe.mpr (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1).1
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ x ∈ T, (F.filter (fun p => p.1 = x)).card
        ≤ ∑ _x ∈ T, 4 := Finset.sum_le_sum fun x hx => ?_
      _ = 4 * T.card := by simp [mul_comm]
    by_cases hne : (F.filter (fun p => p.1 = x)).Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      obtain ⟨hp₀F, hx₀⟩ := Finset.mem_filter.mp hp₀
      obtain ⟨_, hp₀ne, hp₀sl, hp₀4⟩ := Finset.mem_filter.mp hp₀F
      let L₀ := line[ℝ, x, p₀.2]
      have hL₀4 : L₀ ∈ linesWithPointsFor 4 (T : Set ℝ²) := by dsimp only [L₀]; rw [← hx₀]; exact hp₀4
      have hfib_le : (F.filter (fun p => p.1 = x)).card ≤ (T.filter (fun y => y ∈ L₀)).card := by
        refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
        · intro p hp
          obtain ⟨hpF, hpx⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
          obtain ⟨hpP, hpne, hpsl, _⟩ := Finset.mem_filter.mp hpF
          have hyT := (Finset.mem_product.mp hpP).2
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hyT, ?_⟩)
          rw [hpx] at hpsl hpne
          rw [hx₀] at hp₀ne hp₀sl
          have hdy : p₀.2 1 - x 1 ≠ 0 := by
            intro h0
            have h1 : x 0 = p₀.2 0 := by linarith
            have h2 : x 1 = p₀.2 1 := by linarith
            apply hp₀ne
            ext i
            fin_cases i
            · exact h1
            · exact h2
          rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
          refine ⟨(p.2 1 - x 1) / (p₀.2 1 - x 1), ?_⟩
          rw [AffineMap.lineMap_apply_module]
          ext i; fin_cases i
          · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            have hs1 : p.2 0 - x 0 = (3 : ℝ) * (p.2 1 - x 1) := by linarith
            have hs0 : p₀.2 0 - x 0 = (3 : ℝ) * (p₀.2 1 - x 1) := by linarith
            have hmul : (p.2 1 - x 1) / (p₀.2 1 - x 1) * (p₀.2 0 - x 0) = p.2 0 - x 0 := by
              rw [div_mul_eq_mul_div, div_eq_iff hdy, hs1, hs0]; ring
            linarith
          · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            field_simp [hdy]; ring
        · intro p₁ hp₁ p₂ hp₂ h2
          exact Prod.ext ((Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2.trans (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2.symm) h2
      have hcard4 : (T.filter (fun y => y ∈ L₀)).card = 4 := by
        have hnc : ((T.filter (fun y => y ∈ L₀) : Finset ℝ²) : Set ℝ²).ncard = 4 := by
          have hset : ((T.filter (fun y => y ∈ L₀) : Finset ℝ²) : Set ℝ²) = (L₀ : Set ℝ²) ∩ (T : Set ℝ²) := by
            ext z; simp [and_comm]
          rw [hset]; exact hL₀4.2
        rwa [Set.ncard_coe_finset] at hnc
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  calc S.card ≤ ((F ×ˢ T).image (fun q => ({q.1.1, q.1.2, q.2} : Finset ℝ²))).card := Finset.card_le_card hS_sub
    _ ≤ (F ×ˢ T).card := Finset.card_image_le
    _ = F.card * T.card := Finset.card_product _ _
    _ ≤ (4 * T.card) * T.card := Nat.mul_le_mul_right _ hF_le
    _ = 4 * T.card ^ 2 := by ring

end W80P_Erdos101_R3H2R3H2R1H2R1H3R2H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1_H3_R2.H2 :=
  W80P_Erdos101_R3H2R3H2R1H2R1H3R2H2.sol
