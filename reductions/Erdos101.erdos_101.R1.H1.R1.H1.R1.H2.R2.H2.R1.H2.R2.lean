import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R1

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R2

open EuclideanGeometry MvPolynomial Finset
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
  ∀ δ : ℝ, 0 < δ → δ < 1 / 27 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ W1 W2 W3 : Finset ℝ²,
  Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
  N ≤ (W1 ∪ W2 ∪ W3).card →
  δ * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ W1.card →
  δ * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ W2.card →
  δ * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ W3.card →
  3 * W1.card < (W1 ∪ W2 ∪ W3).card →
  NonCollinearFor 5 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²) →
  ∀ C : Finset (W1 × W2 × W3),
  δ * ((W1 ∪ W2 ∪ W3).card : ℝ)^3 ≤ C.card →
  (∀ e ∈ C, (e.2.2 : ℝ²) ∉ line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∧
  ∃ x : W1, ∃ y : W2, ∃ z : W3,
  (x : ℝ²) ∈ line[ℝ,(e.2.1 : ℝ²),(e.2.2 : ℝ²)] ∧
  (y : ℝ²) ∈ line[ℝ,(e.1 : ℝ²),(e.2.2 : ℝ²)] ∧
  (z : ℝ²) ∈ line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∧
  (z : ℝ²) ∉ line[ℝ,(x : ℝ²),(y : ℝ²)]) →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
  c * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
  ((W1 ∪ W2 ∪ W3).filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R2
