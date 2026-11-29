import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R2.H1

Credit: @DPS0340
-/

namespace W16P_Erdos101_R1H2R2H2R2H2R1H3R2H1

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

private lemma slope_line_eq {p q : ℝ²} (hpq : p ≠ q) (hφ : p 1 - 2 * p 0 = q 1 - 2 * q 0) :
    (affineSpan ℝ {p, q} : Set ℝ²) = {u : ℝ² | u 1 - 2 * u 0 = p 1 - 2 * p 0} := by
  have h0ne : q 0 - p 0 ≠ 0 := by
    intro h0
    apply hpq; ext i; fin_cases i
    · exact (sub_eq_zero.mp h0).symm
    · change p 1 = q 1
      have : q 0 = p 0 := sub_eq_zero.mp h0; linarith
  ext u
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [Set.mem_setOf_eq, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination t * (-hφ)
  · intro hu
    simp only [Set.mem_setOf_eq] at hu
    refine ⟨(u 0 - p 0) / (q 0 - p 0), ?_⟩
    ext i
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases i
    · change (u 0 - p 0) / (q 0 - p 0) * (q 0 - p 0) + p 0 = u 0
      rw [div_mul_cancel₀ _ h0ne]; ring
    · change (u 0 - p 0) / (q 0 - p 0) * (q 1 - p 1) + p 1 = u 1
      have hq1 : q 1 - p 1 = 2 * (q 0 - p 0) := by linarith
      rw [hq1, show (u 0 - p 0) / (q 0 - p 0) * (2 * (q 0 - p 0)) = 2 * ((u 0 - p 0) / (q 0 - p 0) * (q 0 - p 0)) by ring,
        div_mul_cancel₀ _ h0ne]
      linarith

theorem sol : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R2.H1 := by
  intro S A hA
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint (fun L => S.filter (· ∈ L)) := by
    intro L₁ hL₁ L₂ hL₂ hne
    change Disjoint (S.filter (· ∈ L₁)) (S.filter (· ∈ L₂))
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨⟨⟨a₁, _, b₁, _, hab₁, rfl⟩, _⟩, p₁, _, q₁, _, hp₁, hq₁, hpq₁, hφ₁⟩ := hA L₁ hL₁
    obtain ⟨⟨⟨a₂, _, b₂, _, hab₂, rfl⟩, _⟩, p₂, _, q₂, _, hp₂, hq₂, hpq₂, hφ₂⟩ := hA L₂ hL₂
    have h1 := (affineSpan_pair_eq_of_mem hab₁ hpq₁ hp₁ hq₁) ▸ slope_line_eq hpq₁ hφ₁
    have h2 := (affineSpan_pair_eq_of_mem hab₂ hpq₂ hp₂ hq₂) ▸ slope_line_eq hpq₂ hφ₂
    have hx1' : (fun x : ℝ² => x 1 - 2 * x 0) x = (fun x : ℝ² => x 1 - 2 * x 0) p₁ := by
      have : x ∈ (affineSpan ℝ {a₁, b₁} : Set ℝ²) := (Finset.mem_filter.mp hx₁).2
      rw [h1] at this; exact this
    have hx2' : (fun x : ℝ² => x 1 - 2 * x 0) x = (fun x : ℝ² => x 1 - 2 * x 0) p₂ := by
      have : x ∈ (affineSpan ℝ {a₂, b₂} : Set ℝ²) := (Finset.mem_filter.mp hx₂).2
      rw [h2] at this; exact this
    apply hne
    apply SetLike.coe_injective
    rw [h1, h2]
    ext u; simp only [Set.mem_setOf_eq]
    constructor <;> intro h <;> linarith
  have hcard4 : ∀ L ∈ A, (S.filter (· ∈ L)).card = 4 := by
    intro L hL
    have h4 := (hA L hL).1.2
    have hset : ((S.filter (· ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext x; simp [and_comm]
    have hnc := Set.ncard_coe_finset (S.filter (· ∈ L))
    rw [hset, h4] at hnc
    exact hnc.symm
  have h4A : 4 * A.card ≤ S.card := by
    calc 4 * A.card = ∑ _L ∈ A, 4 := by simp [mul_comm]
      _ = ∑ L ∈ A, (S.filter (· ∈ L)).card := Finset.sum_congr rfl fun L hL => (hcard4 L hL).symm
      _ = (A.biUnion (fun L => S.filter (· ∈ L))).card := (Finset.card_biUnion hdisj).symm
      _ ≤ S.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
  omega

end W16P_Erdos101_R1H2R2H2R2H2R1H3R2H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R2.H1 :=
  W16P_Erdos101_R1H2R2H2R2H2R1H3R2H1.sol
