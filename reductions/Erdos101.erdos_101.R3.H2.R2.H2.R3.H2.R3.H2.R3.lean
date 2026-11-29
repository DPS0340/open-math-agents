import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R3

open EuclideanGeometry Finset
open scoped Classical

def H1 : Prop :=
  ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ L₁ ∈ A, ∀ L₂ ∈ A, L₁ ≠ L₂ →
      ((S.filter (fun p => p ∈ L₁)) ∩ (S.filter (fun p => p ∈ L₂))).card ≤ 1

def H2 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * A.card ≤ S.card * (S.card - 1)

def H3 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card + 1 ≤ S.card

def H4 : Prop :=
  ∀ s C : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
  NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
  (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
    a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
  (∀ G ⊆ B,
    let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
    (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
      3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
      ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
    T.card ^ 2 ≤ s * U.card ^ 2) →
  (∀ A : Finset (AffineSubspace ℝ ℝ²), (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    (∀ L₁ ∈ A, ∀ L₂ ∈ A, L₁ ≠ L₂ → ((T.filter (fun p => p ∈ L₁)) ∩ (T.filter (fun p => p ∈ L₂))).card ≤ 1) ∧
    12 * A.card ≤ T.card * (T.card - 1) ∧
    (∀ p ∈ T, 3 * (A.filter (fun L => p ∈ L)).card + 1 ≤ T.card)) →
  ¬ ∃ (U : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)),
    U ⊆ T ∧ T.card ≤ 4 * s * U.card ∧ T.card ^ 2 ≤ 4 * s * L.card ∧
    (∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ ∀ b ∈ B, b ∉ l) ∧
    (∀ p ∈ U, T.card ≤ 4 * s * (L.filter (p ∈ ·)).card)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3.H2 := by
  intro h1 h2 h3 h4 s C hs
  obtain ⟨N, hN⟩ := h4 s C hs
  refine ⟨N, fun T B hTN h5 hBT hB hcov hG => ?_⟩
  exact hN T B hTN h5 hBT hB hcov hG (fun A hA => ⟨h1 T A hA, h2 T h5 A hA, h3 T h5 A hA⟩)

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R3
