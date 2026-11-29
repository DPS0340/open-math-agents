import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R3

namespace OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R3_H2_R2

open EuclideanGeometry MvPolynomial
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
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ U0 U1 U2 : Finset ℝ², U0.card ≤ n → U1.card ≤ n → U2.card ≤ n →
  ∀ G : MvPolynomial (Fin 2) ℝ, Irreducible G → 4 ≤ G.totalDegree → G.totalDegree ≤ d →
  (∀ p ∈ U0, eval (fun i => p i) G = 0) →
  (∀ p ∈ U1, eval (fun i => p i) G = 0) →
  (∀ p ∈ U2, eval (fun i => p i) G = 0) →
  ∀ B : Finset (AffineSubspace ℝ ℝ²),
  (∀ L ∈ B, ∃ p0 ∈ U0, ∃ p1 ∈ U1, ∃ p2 ∈ U2,
  p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 ∧ L = line[ℝ, p0, p1] ∧ p2 ∈ L) →
  (B.card : ℝ) < η * (n : ℝ) ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R3.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R3_H2_R2
