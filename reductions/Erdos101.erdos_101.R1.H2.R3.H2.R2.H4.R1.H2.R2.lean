import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R1

namespace OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R1_H2_R2

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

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
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ S U0 U1 U2 U3 : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
  (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
  (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
  U0 ⊆ S → U1 ⊆ S → U2 ⊆ S → U3 ⊆ S →
  Disjoint U0 U1 → Disjoint U0 U2 → Disjoint U0 U3 →
  Disjoint U1 U2 → Disjoint U1 U3 → Disjoint U2 U3 →
  ∀ G0 G1 G2 G3 : MvPolynomial (Fin 2) ℝ,
  Irreducible G0 → Irreducible G1 → Irreducible G2 → Irreducible G3 →
  G0.totalDegree ≤ d → G1.totalDegree ≤ d → G2.totalDegree ≤ d → G3.totalDegree ≤ d →
  (∀ p ∈ U0, eval (fun i => p i) G0 = 0) →
  (∀ p ∈ U1, eval (fun i => p i) G1 = 0) →
  (∀ p ∈ U2, eval (fun i => p i) G2 = 0) →
  (∀ p ∈ U3, eval (fun i => p i) G3 = 0) →
  (∀ p ∈ U0, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
  ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) G0 = 0) →
  (∀ p ∈ U1, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
  ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) G1 = 0) →
  (∀ p ∈ U2, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
  ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) G2 = 0) →
  (∀ p ∈ U3, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
  ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) G3 = 0) →
  ∀ B : Finset (AffineSubspace ℝ ℝ²), η * (n : ℝ) ^ 2 ≤ (B.card : ℝ) →
  (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
  (U0.filter (fun p => p ∈ L)).card = 1 ∧
  (U1.filter (fun p => p ∈ L)).card = 1 ∧
  (U2.filter (fun p => p ∈ L)).card = 1 ∧
  (U3.filter (fun p => p ∈ L)).card = 1) →
  (∀ p ∈ U0 ∪ U1 ∪ U2 ∪ U3, η * (n : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ)) →
  False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R1.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R1_H2_R2
