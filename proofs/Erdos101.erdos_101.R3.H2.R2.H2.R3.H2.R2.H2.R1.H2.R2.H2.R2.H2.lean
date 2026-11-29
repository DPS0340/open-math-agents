import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R1.H2.R2.H2.R2.H2

Credit: @DPS0340
-/

namespace W61P_Erdos101_R3H2R2H2R3H2R2H2R1H2R2H2R2H2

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

theorem sol : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R2.H2 := by
  classical
  intro S A hA
  have hL_card : ∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    have hnc : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := (hA L hL).2
    have hset : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext x; simp [and_comm]
    rw [← Set.ncard_coe_finset, hset, hnc]
  constructor
  · simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    simp_rw [← Finset.card_filter]
    calc ∑ L ∈ A, (S.filter (fun p => p ∈ L)).card
        = ∑ _L ∈ A, 4 := Finset.sum_congr rfl fun L hL => hL_card L hL
      _ = 4 * A.card := by simp [mul_comm]
  · intro p hpS
    let Ap := A.filter (fun L => p ∈ L)
    let f : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.erase p).filter (fun q => q ∈ L)
    have hf_card : ∀ L ∈ Ap, (f L).card = 3 := by
      intro L hL
      have hLA : L ∈ A := (Finset.mem_filter.mp hL).1
      have hpL : p ∈ L := (Finset.mem_filter.mp hL).2
      have hfeq : f L = (S.filter (fun q => q ∈ L)).erase p := by
        ext q; simp only [f, Finset.mem_filter, Finset.mem_erase]; tauto
      rw [hfeq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hpS, hpL⟩), hL_card L hLA]
    have hdisj : Set.PairwiseDisjoint (Ap : Set (AffineSubspace ℝ ℝ²)) f := by
      intro L₁ hL₁ L₂ hL₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq₁ hq₂
      have hL₁' : L₁ ∈ Ap := hL₁
      have hL₂' : L₂ ∈ Ap := hL₂
      have hqne : q ≠ p := (Finset.mem_erase.mp (Finset.mem_filter.mp hq₁).1).1
      have hqL₁ : q ∈ L₁ := (Finset.mem_filter.mp hq₁).2
      have hqL₂ : q ∈ L₂ := (Finset.mem_filter.mp hq₂).2
      have hpL₁ : p ∈ L₁ := (Finset.mem_filter.mp hL₁').2
      have hpL₂ : p ∈ L₂ := (Finset.mem_filter.mp hL₂').2
      obtain ⟨a₁, _, b₁, _, hab₁, hL₁eq⟩ := (hA L₁ (Finset.mem_filter.mp hL₁').1).1
      obtain ⟨a₂, _, b₂, _, hab₂, hL₂eq⟩ := (hA L₂ (Finset.mem_filter.mp hL₂').1).1
      have heq₁ : line[ℝ, p, q] = L₁ :=
        (affineSpan_pair_eq_of_mem hab₁ hqne.symm (hL₁eq.symm ▸ hpL₁) (hL₁eq.symm ▸ hqL₁)).trans hL₁eq
      have heq₂ : line[ℝ, p, q] = L₂ :=
        (affineSpan_pair_eq_of_mem hab₂ hqne.symm (hL₂eq.symm ▸ hpL₂) (hL₂eq.symm ▸ hqL₂)).trans hL₂eq
      exact hne (heq₁.symm.trans heq₂)
    have hsub : Ap.biUnion f ⊆ S.erase p := by
      intro q hq
      obtain ⟨L, _, hqf⟩ := Finset.mem_biUnion.mp hq
      exact (Finset.mem_filter.mp hqf).1
    have hle : (Ap.biUnion f).card ≤ (S.erase p).card := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, Finset.card_erase_of_mem hpS] at hle
    have hsum3 : ∑ L ∈ Ap, (f L).card = 3 * Ap.card := by
      calc ∑ L ∈ Ap, (f L).card = ∑ _L ∈ Ap, 3 := Finset.sum_congr rfl fun L hL => hf_card L hL
        _ = 3 * Ap.card := by simp [mul_comm]
    dsimp only [Ap] at hsum3 hle
    omega

end W61P_Erdos101_R3H2R2H2R3H2R2H2R1H2R2H2R2H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R2.H2 :=
  W61P_Erdos101_R3H2R2H2R3H2R2H2R1H2R2H2R2H2.sol
