import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3_H3_R2

open EuclideanGeometry Finset
open scoped BigOperators Classical
open MvPolynomial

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
  ∀ K : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ V B : Finset ℝ²,
  N ≤ V.card → Disjoint V B → NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
  B.card ^ 2 ≤ K * V.card →
  (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (V.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
  (∀ p ∈ V, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
  ∀ V0 V1 V2 V3 : Finset ℝ²,
  V0 ⊆ V ∧ V1 ⊆ V ∧ V2 ⊆ V ∧ V3 ⊆ V →
  Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
  Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 →
  η * (V.card : ℝ) ≤ V0.card →
  η * (V.card : ℝ) ≤ V1.card →
  η * (V.card : ℝ) ≤ V2.card →
  η * (V.card : ℝ) ≤ V3.card →
  ∀ A : Finset (AffineSubspace ℝ ℝ²),
  η * (V.card : ℝ) ^ 2 ≤ A.card →
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
  (V0.filter (fun p => p ∈ L)).card = 1 ∧
  (V1.filter (fun p => p ∈ L)).card = 1 ∧
  (V2.filter (fun p => p ∈ L)).card = 1 ∧
  (V3.filter (fun p => p ∈ L)).card = 1) →
  (∀ p ∈ V0, η * (V.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card) →
  η ^ 2 * (V.card : ℝ) ^ 3 ≤ ∑ p ∈ V1, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 →
  η ^ 2 * (V.card : ℝ) ^ 3 ≤ ∑ p ∈ V2, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 →
  η ^ 2 * (V.card : ℝ) ^ 3 ≤ ∑ p ∈ V3, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 →
  False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3.H3 := by
  intro h1 h2 h3 h4 _ _
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3_H3_R2
