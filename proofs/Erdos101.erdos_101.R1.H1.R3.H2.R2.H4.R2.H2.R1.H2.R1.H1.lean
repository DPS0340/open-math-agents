import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H1.R3.H2.R2.H4.R2.H2.R1.H2.R1.H1

Credit: @DPS0340
-/

namespace W43P_Erdos101_R1H1R3H2R2H4R2H2R1H2R1H1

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

theorem sol : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R1_H2_R1.H1 := by
  classical
  intro S W hWS q hqS hqW hrich hlt
  let P : Finset (AffineSubspace ℝ ℝ²) := W.image (fun p => line[ℝ, q, p])
  let F : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => W.filter (fun b => b ∈ L)
  have hline_eq : ∀ p ∈ W, ∀ b ∈ W, b ∈ line[ℝ, q, p] → line[ℝ, q, b] = line[ℝ, q, p] := by
    intro p hp b hb hbL
    have hqp : q ≠ p := fun h => hqW (h ▸ hp)
    have hqb : q ≠ b := fun h => hqW (h ▸ hb)
    exact affineSpan_pair_eq_of_mem hqp hqb (left_mem_affineSpan_pair ℝ q p) hbL
  have hdisj : (P : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint F := by
    intro L₁ hL₁ L₂ hL₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro b hb₁ hb₂
    apply hne
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hL₁)
    obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hL₂)
    have e1 := hline_eq p₁ hp₁ b (Finset.mem_filter.mp hb₁).1 (Finset.mem_filter.mp hb₁).2
    have e2 := hline_eq p₂ hp₂ b (Finset.mem_filter.mp hb₂).1 (Finset.mem_filter.mp hb₂).2
    exact e1.symm.trans e2
  have hcard_bounds : ∀ L ∈ P, 1 ≤ (F L).card ∧ (F L).card ≤ 3 := by
    intro L hL
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hL
    constructor
    · exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, right_mem_affineSpan_pair ℝ q p⟩⟩
    · have hcoe : ((S.filter (fun r => r ∈ line[ℝ, q, p]) : Finset ℝ²) : Set ℝ²) =
          (line[ℝ, q, p] : Set ℝ²) ∩ (S : Set ℝ²) := by ext r; simp [and_comm]
      have hcard4 : (S.filter (fun r => r ∈ line[ℝ, q, p])).card = 4 := by
        rw [← Set.ncard_coe_finset, hcoe]; exact (hrich p hp).2
      have hq_mem : q ∈ S.filter (fun r => r ∈ line[ℝ, q, p]) :=
        Finset.mem_filter.mpr ⟨hqS, left_mem_affineSpan_pair ℝ q p⟩
      have hsub : F (line[ℝ, q, p]) ⊆ (S.filter (fun r => r ∈ line[ℝ, q, p])).erase q := by
        intro b hb
        obtain ⟨hbW, hbL⟩ := Finset.mem_filter.mp hb
        exact Finset.mem_erase.mpr ⟨fun h => hqW (h ▸ hbW), Finset.mem_filter.mpr ⟨hWS hbW, hbL⟩⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hq_mem, hcard4] at hle
      exact hle
  let Pj : ℕ → Finset (AffineSubspace ℝ ℝ²) := fun j => P.filter (fun L => (F L).card = j)
  let Wj : ℕ → Finset ℝ² := fun j => W.filter (fun p => (F (line[ℝ, q, p])).card = j)
  have hWj_eq : ∀ j, Wj j = (Pj j).biUnion F := by
    intro j; ext p
    simp only [Wj, Pj, F, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hpW, hcard⟩
      exact ⟨line[ℝ, q, p], ⟨Finset.mem_image.mpr ⟨p, hpW, rfl⟩, hcard⟩, hpW, right_mem_affineSpan_pair ℝ q p⟩
    · rintro ⟨L, ⟨hLP, hcard⟩, hpW, hpL⟩
      obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hLP
      have heq := hline_eq p₀ hp₀ p hpW hpL
      exact ⟨hpW, by rw [heq]; exact hcard⟩
  have hWj_card : ∀ j, (Wj j).card = j * (Pj j).card := by
    intro j
    rw [hWj_eq j, Finset.card_biUnion (hdisj.subset (Finset.filter_subset _ _))]
    have hcongr : ∑ L ∈ Pj j, (F L).card = ∑ _L ∈ Pj j, j :=
      Finset.sum_congr rfl fun L hL => (Finset.mem_filter.mp hL).2
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  have hP_part : P.card = (Pj 1).card + (Pj 2).card + (Pj 3).card := by
    have hun : P = Pj 1 ∪ (Pj 2 ∪ Pj 3) := by
      ext L; simp only [Pj, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hL
        have h13 := hcard_bounds L hL
        rcases (by omega : (F L).card = 1 ∨ (F L).card = 2 ∨ (F L).card = 3) with h | h | h
        · exact Or.inl ⟨hL, h⟩
        · exact Or.inr (Or.inl ⟨hL, h⟩)
        · exact Or.inr (Or.inr ⟨hL, h⟩)
      · rintro (⟨hL, _⟩ | ⟨hL, _⟩ | ⟨hL, _⟩) <;> exact hL
    have hd12 : Disjoint (Pj 1) (Pj 2 ∪ Pj 3) := by
      rw [Finset.disjoint_left]; intro L h1 h23
      simp only [Pj, Finset.mem_union, Finset.mem_filter] at h1 h23; omega
    have hd23 : Disjoint (Pj 2) (Pj 3) := by
      rw [Finset.disjoint_left]; intro L h2 h3
      simp only [Pj, Finset.mem_filter] at h2 h3; omega
    rw [hun, Finset.card_union_of_disjoint hd12, Finset.card_union_of_disjoint hd23]; omega
  have hW_part : W.card = (Wj 1).card + (Wj 2).card + (Wj 3).card := by
    have hun : W = Wj 1 ∪ (Wj 2 ∪ Wj 3) := by
      ext p; simp only [Wj, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        have h13 := hcard_bounds (line[ℝ, q, p]) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
        rcases (by omega : (F (line[ℝ, q, p])).card = 1 ∨ (F (line[ℝ, q, p])).card = 2 ∨ (F (line[ℝ, q, p])).card = 3) with h | h | h
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr (Or.inl ⟨hp, h⟩)
        · exact Or.inr (Or.inr ⟨hp, h⟩)
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hd12 : Disjoint (Wj 1) (Wj 2 ∪ Wj 3) := by
      rw [Finset.disjoint_left]; intro p h1 h23
      simp only [Wj, Finset.mem_union, Finset.mem_filter] at h1 h23; omega
    have hd23 : Disjoint (Wj 2) (Wj 3) := by
      rw [Finset.disjoint_left]; intro p h2 h3
      simp only [Wj, Finset.mem_filter] at h2 h3; omega
    rw [hun, Finset.card_union_of_disjoint hd12, Finset.card_union_of_disjoint hd23]; omega
  have hW1 := hWj_card 1
  have hW2 := hWj_card 2
  have hW3 := hWj_card 3
  change 2 * P.card < W.card at hlt
  by_cases h2 : 3 * W.card ≤ 7 * (Wj 2).card
  · exact ⟨2, by decide, h2⟩
  · refine ⟨3, by decide, ?_⟩
    change 3 * W.card ≤ 7 * (Wj 3).card
    omega

end W43P_Erdos101_R1H1R3H2R2H4R2H2R1H2R1H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R1_H2_R1.H1 :=
  W43P_Erdos101_R1H1R3H2R2H4R2H2R1H2R1H1.sol
