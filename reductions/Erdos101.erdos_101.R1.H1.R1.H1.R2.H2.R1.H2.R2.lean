import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1_H2_R2

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

def H1 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4

def H2 : Prop :=
  ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ L₁ ∈ A, ∀ L₂ ∈ A, L₁ ≠ L₂ →
      ((S.filter (fun p => p ∈ L₁)) ∩ (S.filter (fun p => p ∈ L₂))).card ≤ 1

def H3 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∑ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4 * A.card

def H4 : Prop :=
  ∀ s C : ℕ, 0 < s → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ n : ℕ, N ≤ n → ∀ T V B : Finset ℝ², T.card ≤ n → B ⊆ V → V ⊆ T →
  NonCollinearFor 5 (T : Set ℝ²) → B.card ^ 2 ≤ C * n →
  ∀ (W : ℝ² → Finset ℝ²) (χ : ℝ² → Fin 4 × Fin 4) (G' : Finset (AffineSubspace ℝ ℝ²)),
  n ^ 2 ≤ s * G'.card →
  (∀ p ∈ T, p ∉ B → W p ⊆ B ∧ (W p).card = 4 ∧
    ∃ a ∈ W p, ∃ b ∈ W p, ∃ c' ∈ W p, ∃ e ∈ W p,
      a ≠ b ∧ c' ≠ e ∧ line[ℝ, a, b] ≠ line[ℝ, c', e] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c', e]) →
  (∀ L ∈ G', 3 ≤ (V.filter (fun p => p ∈ L)).card) →
  (∀ L ∈ G', L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ (∀ p ∈ T, p ∈ L → p ∉ B) ∧
    (∀ p ∈ T, p ∈ L → ∀ q ∈ T, q ∈ L → p ≠ q → ∀ a ∈ W p, ∀ b ∈ W p, ∀ z ∈ W q, z ∉ line[ℝ, a, b]) ∧
    (∀ p ∈ T, ∀ q ∈ T, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) ∧
    ∃ pts : Fin 4 ↪ ℝ², ∀ i, pts i ∈ T ∧ pts i ∈ L ∧ ∀ j : Fin 4, ∃ a ∈ W (pts i), χ a = (i, j)) →
  (∀ L ∈ G', (T.filter (fun p => p ∈ L)).card = 4) →
  (∀ L₁ ∈ G', ∀ L₂ ∈ G', L₁ ≠ L₂ → ((T.filter (fun p => p ∈ L₁)) ∩ (T.filter (fun p => p ∈ L₂))).card ≤ 1) →
  ∑ L ∈ G', (T.filter (fun p => p ∈ L)).card = 4 * G'.card →
  ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
    c * (n : ℝ) ≤ (V.filter (fun p => eval (fun i => p i) P = 0)).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4 s C hs
  obtain ⟨d, c, hc, N, hN⟩ := h4 s C hs
  refine ⟨d, c, hc, N, fun n hn T V B hTn hBV hVT h5 hB W χ G' hGcard hW hG3 hG => ?_⟩
  have hG4 : ∀ L ∈ G', L ∈ linesWithPointsFor 4 (T : Set ℝ²) := fun L hL => (hG L hL).1
  exact hN n hn T V B hTn hBV hVT h5 hB W χ G' hGcard hW hG3 hG (h1 T h5 G' hG4) (h2 T G' hG4) (h3 T h5 G' hG4)

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1_H2_R2
