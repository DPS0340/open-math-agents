import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R3
import Mathlib

open EuclideanGeometry
open scoped Classical

private lemma peel_aux (W : Finset ℝ²) (c : ℝ) (hc : 0 ≤ c) :
    ∀ k : ℕ, ∀ (U : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)), U.card ≤ k →
      ∃ B' ⊆ B,
        (B.card : ℝ) - c * (W.card : ℝ) * (U.card : ℝ) ≤ (B'.card : ℝ) ∧
        ∀ L ∈ B', ∀ p ∈ U, p ∈ L →
          c * (W.card : ℝ) ≤ ((B'.filter (fun L' => p ∈ L')).card : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro U B hU
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hU)
    refine ⟨B, Finset.Subset.refl _, ?_, ?_⟩
    · simp [hU0]
    · intro L _ p hp
      simp [hU0] at hp
  | succ k ih =>
    intro U B hU
    by_cases hok : ∀ L ∈ B, ∀ p ∈ U, p ∈ L →
        c * (W.card : ℝ) ≤ ((B.filter (fun L' => p ∈ L')).card : ℝ)
    · refine ⟨B, Finset.Subset.refl _, ?_, hok⟩
      have hnn : 0 ≤ c * (W.card : ℝ) * (U.card : ℝ) := by positivity
      linarith
    · push Not at hok
      rcases hok with ⟨L₀, hL₀, p₀, hp₀U, hp₀L₀, hlt⟩
      let U₁ : Finset ℝ² := U.erase p₀
      let B₁ : Finset (AffineSubspace ℝ ℝ²) := B.filter (fun L' => p₀ ∉ L')
      have hU₁card : U₁.card + 1 = U.card := Finset.card_erase_add_one hp₀U
      have hU₁le : U₁.card ≤ k := by omega
      obtain ⟨B', hB'sub, hB'card, hB'deg⟩ := ih U₁ B₁ hU₁le
      have hsplit : (B.filter (fun L' => p₀ ∈ L')).card + B₁.card = B.card :=
        Finset.card_filter_add_card_filter_not (s := B) (p := fun L' => p₀ ∈ L')
      have hsplitR : ((B.filter (fun L' => p₀ ∈ L')).card : ℝ) + (B₁.card : ℝ) = (B.card : ℝ) := by
        exact_mod_cast hsplit
      have hU₁R : (U₁.card : ℝ) + 1 = (U.card : ℝ) := by exact_mod_cast hU₁card
      refine ⟨B', hB'sub.trans (Finset.filter_subset _ _), ?_, ?_⟩
      · nlinarith
      · intro L hL p hpU hpL
        have hpne : p ≠ p₀ := by
          rintro rfl
          exact (Finset.mem_filter.mp (hB'sub hL)).2 hpL
        exact hB'deg L hL p (Finset.mem_erase.mpr ⟨hpne, hpU⟩) hpL

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R3.H1 := by
  intro W A c hc
  obtain ⟨A', hsub, hcard, hdeg⟩ := peel_aux W c hc W.card W A le_rfl
  refine ⟨A', hsub, ?_, hdeg⟩
  linarith [show c * (W.card : ℝ) ^ 2 = c * (W.card : ℝ) * (W.card : ℝ) by ring]
