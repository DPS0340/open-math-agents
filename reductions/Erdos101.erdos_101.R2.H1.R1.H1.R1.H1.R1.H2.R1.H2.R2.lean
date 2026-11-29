import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R1

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical Finset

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
  ∀ ρ : ℝ, 0 < ρ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
  N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ T : Finset (S × S × S), ρ * (S.card : ℝ) ^ 2 ≤ T.card →
  (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
  (∃ c : ℝ² → Fin 3, ∀ e ∈ T, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
  (∀ e ∈ T, line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
  (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
  (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 ∧
  (e.2.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0) →
  ∃ U ⊆ T, η * (S.card : ℝ) ^ 2 ≤ U.card ∧
  ∀ a : (S × S × S) → ℝˣ,
  (∀ e ∈ U, (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (1 - (a e : ℝ)) • (e.2.1 : ℝ²)) →
  ∀ x i j, Relation.EqvGen (fun p q : ℝ² × ℝˣ =>
  ∃ e ∈ U, (e.2.2 : ℝ²) = p.1 ∧ (e.1 : ℝ²) = q.1 ∧ a e = q.2 / p.2)
  (x, i) (x, j) → i = j

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2
