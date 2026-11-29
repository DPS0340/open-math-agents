import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2_H3_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R2.H3.R2.H3

Credit: @DPS0340
-/

namespace W42P_Erdos101_R3H2R1H2R1H2R2H3R2H3

open EuclideanGeometry
open scoped Classical

private lemma peel_four (δ : ℝ) (V : Finset ℝ²) (G : Finset (AffineSubspace ℝ ℝ²)) :
    ∀ m : ℕ, ∀ (V' : Finset ℝ²) (G' : Finset (AffineSubspace ℝ ℝ²)),
      V'.card = m →
      V' ⊆ V → G' ⊆ G →
      (∀ L ∈ G', L ∈ linesWithPointsFor 4 (V' : Set ℝ²)) →
      (G.card : ℝ) ≤ (G'.card : ℝ) + (δ / 2) * (V.card : ℝ) * ((V \ V').card : ℝ) →
      ∃ (V'' : Finset ℝ²) (G'' : Finset (AffineSubspace ℝ ℝ²)),
        V'' ⊆ V ∧ G'' ⊆ G ∧
        (G.card : ℝ) ≤ (G''.card : ℝ) + (δ / 2) * (V.card : ℝ) * ((V \ V'').card : ℝ) ∧
        (∀ L ∈ G'', L ∈ linesWithPointsFor 4 (V'' : Set ℝ²)) ∧
        (∀ p ∈ V'', (δ / 2) * (V.card : ℝ) ≤ ((G''.filter (fun L => p ∈ L)).card : ℝ))
  | 0, V', G', hm, hVsub, hGsub, hG4, hpot => by
    refine ⟨V', G', hVsub, hGsub, hpot, hG4, fun p hp => ?_⟩
    exact absurd (Finset.card_pos.mpr ⟨p, hp⟩) (by omega)
  | m + 1, V', G', hm, hVsub, hGsub, hG4, hpot => by
    classical
    by_cases hgood : ∀ p ∈ V', (δ / 2) * (V.card : ℝ) ≤ ((G'.filter (fun L => p ∈ L)).card : ℝ)
    · exact ⟨V', G', hVsub, hGsub, hpot, hG4, hgood⟩
    · push Not at hgood
      obtain ⟨p₀, hp₀, hdeg⟩ := hgood
      let V₁ : Finset ℝ² := V'.erase p₀
      let G₁ : Finset (AffineSubspace ℝ ℝ²) := G'.filter (fun L => p₀ ∉ L)
      have hm₁ : V₁.card = m := by
        rw [Finset.card_erase_of_mem hp₀, hm]; omega
      have hV₁sub : V₁ ⊆ V := (Finset.erase_subset _ _).trans hVsub
      have hG₁sub : G₁ ⊆ G := (Finset.filter_subset _ _).trans hGsub
      have hG₁4 : ∀ L ∈ G₁, L ∈ linesWithPointsFor 4 (V₁ : Set ℝ²) := by
        intro L hL
        obtain ⟨hLG', hp₀L⟩ := Finset.mem_filter.mp hL
        obtain ⟨⟨a, haV', b, hbV', hab, hLeq⟩, hncard⟩ := hG4 L hLG'
        have haL : a ∈ L := hLeq ▸ subset_affineSpan ℝ ({a, b} : Set ℝ²) (Set.mem_insert a _)
        have hbL : b ∈ L := hLeq ▸ subset_affineSpan ℝ ({a, b} : Set ℝ²) (Set.mem_insert_of_mem a rfl)
        have haV₁ : a ∈ (V₁ : Set ℝ²) :=
          Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h => hp₀L (h ▸ haL), Finset.mem_coe.mp haV'⟩)
        have hbV₁ : b ∈ (V₁ : Set ℝ²) :=
          Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h => hp₀L (h ▸ hbL), Finset.mem_coe.mp hbV'⟩)
        have hinter : (L : Set ℝ²) ∩ (V₁ : Set ℝ²) = (L : Set ℝ²) ∩ (V' : Set ℝ²) := by
          ext x
          simp only [Set.mem_inter_iff, Finset.mem_coe, V₁, Finset.mem_erase]
          exact ⟨fun ⟨hxL, _, hxV'⟩ => ⟨hxL, hxV'⟩,
            fun ⟨hxL, hxV'⟩ => ⟨hxL, fun h => hp₀L (h ▸ hxL), hxV'⟩⟩
        exact ⟨⟨a, haV₁, b, hbV₁, hab, hLeq⟩, by rw [hinter]; exact hncard⟩
      have hGpart : (G₁.card : ℝ) + ((G'.filter (fun L => p₀ ∈ L)).card : ℝ) = (G'.card : ℝ) := by
        have hnat : (G'.filter (fun L => p₀ ∈ L)).card + G₁.card = G'.card :=
          Finset.card_filter_add_card_filter_not (fun L => p₀ ∈ L)
        exact_mod_cast (by omega : G₁.card + (G'.filter (fun L => p₀ ∈ L)).card = G'.card)
      have hsdiff : ((V \ V₁).card : ℝ) = ((V \ V').card : ℝ) + 1 := by
        have heq : V \ V₁ = insert p₀ (V \ V') := by
          ext x
          simp only [V₁, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
          have hp₀V : p₀ ∈ V := hVsub hp₀
          constructor
          · rintro ⟨hxV, hnot⟩
            by_cases hxp : x = p₀
            · exact Or.inl hxp
            · exact Or.inr ⟨hxV, fun hx' => hnot ⟨hxp, hx'⟩⟩
          · rintro (rfl | ⟨hxV, hxnot⟩)
            · exact ⟨hp₀V, fun h => h.1 rfl⟩
            · exact ⟨hxV, fun h => hxnot h.2⟩
        have hp₀_not : p₀ ∉ V \ V' := fun h => (Finset.mem_sdiff.mp h).2 hp₀
        rw [heq, Finset.card_insert_of_notMem hp₀_not, Nat.cast_add, Nat.cast_one]
      have hpot₁ : (G.card : ℝ) ≤ (G₁.card : ℝ) + (δ / 2) * (V.card : ℝ) * ((V \ V₁).card : ℝ) := by
        rw [hsdiff]; linarith
      exact peel_four δ V G m V₁ G₁ hm₁ hV₁sub hG₁sub hG₁4 hpot₁

theorem sol : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2_H3_R2.H3 := by
  intro δ hδ V G hG hGcard
  obtain ⟨V', G', hV'V, hG'G, hpot, hG'4, hdeg⟩ :=
    peel_four δ V G V.card V G rfl Finset.Subset.rfl Finset.Subset.rfl hG (by simp)
  have hsdiff_le : ((V \ V').card : ℝ) ≤ (V.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
  have hmul : (δ / 2) * (V.card : ℝ) * ((V \ V').card : ℝ) ≤ (δ / 2) * (V.card : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsdiff_le (by positivity : (0 : ℝ) ≤ (δ / 2) * (V.card : ℝ))
    linarith [show (δ / 2) * (V.card : ℝ) * (V.card : ℝ) = (δ / 2) * (V.card : ℝ) ^ 2 by ring]
  exact ⟨V', G', hV'V, hG'G, by linarith, hG'4, hdeg⟩

end W42P_Erdos101_R3H2R1H2R1H2R2H3R2H3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2_H3_R2.H3 :=
  W42P_Erdos101_R3H2R1H2R1H2R2H3R2H3.sol
