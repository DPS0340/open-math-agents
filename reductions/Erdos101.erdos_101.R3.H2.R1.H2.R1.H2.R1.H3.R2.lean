import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R2

open EuclideanGeometry
open scoped Classical

def H1 : Prop :=
  ∀ W1 W2 W3 : Finset ℝ², Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 → (W1 ∪ W2 ∪ W3).card = W1.card + W2.card + W3.card

def H2 : Prop :=
  ∀ S X Y Z : Finset ℝ², X ⊆ S → Y ⊆ S → Z ⊆ S → X.card ≤ S.card ∧ Y.card ≤ S.card ∧ Z.card ≤ S.card

def H3 : Prop :=
  ∀ h1 h2 h3 s1 t : ℝ, h3 = (1 - s1) * h1 + s1 * h2 → t * h3 = s1 * h2 → (1 - t) * h3 = (1 - s1) * h1

def H4 : Prop :=
  (∀ W1 W2 W3 : Finset ℝ², Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 → (W1 ∪ W2 ∪ W3).card = W1.card + W2.card + W3.card) →
  (∀ S X Y Z : Finset ℝ², X ⊆ S → Y ⊆ S → Z ⊆ S → X.card ≤ S.card ∧ Y.card ≤ S.card ∧ Z.card ≤ S.card) →
  (∀ h1 h2 h3 s1 t : ℝ, h3 = (1 - s1) * h1 + s1 * h2 → t * h3 = s1 * h2 → (1 - t) * h3 = (1 - s1) * h1) →
  ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
  ∀ V B : Finset ℝ², N ≤ V.card → Disjoint V B →
  NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) → B.card ^ 2 ≤ K * V.card →
  ∀ (χ : ℝ² → Fin 4 × Fin 4) (U : Fin 4 → Finset ℝ²),
  (∀ i, U i ⊆ V) → (∀ i j, i ≠ j → Disjoint (U i) (U j)) →
  (∀ i, ∀ p ∈ U i, ∃ w : Fin 4 → ℝ²,
  (∀ j, w j ∈ B ∧ χ (w j) = (i, j)) ∧
  line[ℝ, w 0, w 1] ≠ line[ℝ, w 2, w 3] ∧ p ∈ line[ℝ, w 0, w 1] ∧ p ∈ line[ℝ, w 2, w 3]) →
  ∀ G : Finset (AffineSubspace ℝ ℝ²),
  (∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ (∀ i, ∃ p ∈ U i, p ∈ L) ∧
  ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
  (G.card : ℝ) < ε * (V.card : ℝ) ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R2
