import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R3
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R1.H2.R2.H2.R3.H1

Credit: @DPS0340
-/

namespace W63P_Erdos101_R3H2R2H2R3H2R2H2R1H2R2H2R3H1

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

private lemma linear_line_iff (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) {p q : ℝ²}
    (hpq : p ≠ q) (heq : a * p 0 + b * p 1 = a * q 0 + b * q 1) (r : ℝ²) :
    r ∈ affineSpan ℝ ({p, q} : Set ℝ²) ↔ a * r 0 + b * r 1 = a * p 0 + b * p 1 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -t * heq
  · intro hr
    rcases hab with ha | hb
    · have hy : q 1 - p 1 ≠ 0 := by
        intro h0; apply hpq; ext i; fin_cases i
        · change p 0 = q 0; apply mul_left_cancel₀ ha
          have h1eq : p 1 = q 1 := by linarith
          rw [h1eq] at heq; linarith
        · change p 1 = q 1; linarith
      refine ⟨(r 1 - p 1) / (q 1 - p 1), ?_⟩
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      ext i; fin_cases i
      · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        change ((r 1 - p 1) / (q 1 - p 1)) * (q 0 - p 0) + p 0 = r 0
        have hdiv : ((r 1 - p 1) / (q 1 - p 1)) * (q 1 - p 1) = r 1 - p 1 := div_mul_cancel₀ _ hy
        apply mul_left_cancel₀ ha
        linear_combination ((r 1 - p 1) / (q 1 - p 1)) * (-heq) - b * hdiv - hr
      · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        change ((r 1 - p 1) / (q 1 - p 1)) * (q 1 - p 1) + p 1 = r 1
        rw [div_mul_cancel₀ _ hy]; ring
    · have hx : q 0 - p 0 ≠ 0 := by
        intro h0; apply hpq; ext i; fin_cases i
        · change p 0 = q 0; linarith
        · change p 1 = q 1; apply mul_left_cancel₀ hb
          have h0eq : p 0 = q 0 := by linarith
          rw [h0eq] at heq; linarith
      refine ⟨(r 0 - p 0) / (q 0 - p 0), ?_⟩
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      ext i; fin_cases i
      · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        change ((r 0 - p 0) / (q 0 - p 0)) * (q 0 - p 0) + p 0 = r 0
        rw [div_mul_cancel₀ _ hx]; ring
      · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        change ((r 0 - p 0) / (q 0 - p 0)) * (q 1 - p 1) + p 1 = r 1
        have hdiv : ((r 0 - p 0) / (q 0 - p 0)) * (q 0 - p 0) = r 0 - p 0 := div_mul_cancel₀ _ hx
        apply mul_left_cancel₀ hb
        linear_combination ((r 0 - p 0) / (q 0 - p 0)) * (-heq) - a * hdiv - hr

private lemma card_linear_lines_le (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0)
    (V : Finset ℝ²) (G : Finset (AffineSubspace ℝ ℝ²))
    (hG : ∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    4 * (G.filter (fun L => ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
      a * p 0 + b * p 1 = a * q 0 + b * q 1)).card ≤ V.card := by
  classical
  let Gk := G.filter (fun L => ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
    a * p 0 + b * p 1 = a * q 0 + b * q 1)
  have hcard4 : ∀ L ∈ Gk, (V.filter (fun r => r ∈ L)).card = 4 := by
    intro L hL
    have hcoe : ((V.filter (fun r => r ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (V : Set ℝ²) := by
      ext r; simp [and_comm]
    rw [← Set.ncard_coe_finset, hcoe]
    exact (hG L (Finset.mem_filter.mp hL).1).2
  have hdisj : (Gk : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint (fun L => V.filter (fun r => r ∈ L)) := by
    intro L₁ hL₁ L₂ hL₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro r hr₁ hr₂
    apply hne
    obtain ⟨hL₁G, p₁, _, q₁, _, hp₁L, hq₁L, hpq₁, hk₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hL₁)
    obtain ⟨hL₂G, p₂, _, q₂, _, hp₂L, hq₂L, hpq₂, hk₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hL₂)
    obtain ⟨⟨a₁, _, b₁, _, hab₁, hL₁eq⟩, _⟩ := hG L₁ hL₁G
    obtain ⟨⟨a₂, _, b₂, _, hab₂, hL₂eq⟩, _⟩ := hG L₂ hL₂G
    have e1 : affineSpan ℝ ({p₁, q₁} : Set ℝ²) = L₁ :=
      (affineSpan_pair_eq_of_mem hab₁ hpq₁ (hL₁eq.symm ▸ hp₁L) (hL₁eq.symm ▸ hq₁L)).trans hL₁eq
    have e2 : affineSpan ℝ ({p₂, q₂} : Set ℝ²) = L₂ :=
      (affineSpan_pair_eq_of_mem hab₂ hpq₂ (hL₂eq.symm ▸ hp₂L) (hL₂eq.symm ▸ hq₂L)).trans hL₂eq
    have hr₁k : a * r 0 + b * r 1 = a * p₁ 0 + b * p₁ 1 :=
      (linear_line_iff a b hab hpq₁ hk₁ r).mp (e1.symm ▸ (Finset.mem_filter.mp hr₁).2)
    have hr₂k : a * r 0 + b * r 1 = a * p₂ 0 + b * p₂ 1 :=
      (linear_line_iff a b hab hpq₂ hk₂ r).mp (e2.symm ▸ (Finset.mem_filter.mp hr₂).2)
    have hp12 : a * p₁ 0 + b * p₁ 1 = a * p₂ 0 + b * p₂ 1 := hr₁k.symm.trans hr₂k
    rw [← e1, ← e2]
    apply SetLike.coe_injective
    ext x
    simp only [SetLike.mem_coe, linear_line_iff a b hab hpq₁ hk₁, linear_line_iff a b hab hpq₂ hk₂, hp12]
  have hsum : 4 * Gk.card = (Gk.biUnion (fun L => V.filter (fun r => r ∈ L))).card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard4, Finset.sum_const, smul_eq_mul, mul_comm]
  calc 4 * Gk.card = (Gk.biUnion (fun L => V.filter (fun r => r ∈ L))).card := hsum
    _ ≤ V.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)

theorem sol : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R3.H1 := by
  classical
  intro V G hG
  constructor
  · have h := card_linear_lines_le (-2) 1 (Or.inr one_ne_zero) V G hG
    convert h using 3
    ext L
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hLG, p, hp, q, hq, hpL, hqL, hpq, heq⟩
      exact ⟨hLG, p, hp, q, hq, hpL, hqL, hpq, by linarith⟩
    · rintro ⟨hLG, p, hp, q, hq, hpL, hqL, hpq, heq⟩
      exact ⟨hLG, p, hp, q, hq, hpL, hqL, hpq, by linarith⟩
  · have h := card_linear_lines_le 2 1 (Or.inr one_ne_zero) V G hG
    convert h using 3
    ext L
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hLG, p, hp, q, hq, hpL, hqL, hpq, heq⟩
      exact ⟨hLG, p, hp, q, hq, hpL, hqL, hpq, by linarith⟩
    · rintro ⟨hLG, p, hp, q, hq, hpL, hqL, hpq, heq⟩
      exact ⟨hLG, p, hp, q, hq, hpL, hqL, hpq, by linarith⟩

end W63P_Erdos101_R3H2R2H2R3H2R2H2R1H2R2H2R3H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R3.H1 :=
  W63P_Erdos101_R3H2R2H2R3H2R2H2R1H2R2H2R3H1.sol
