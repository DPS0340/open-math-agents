import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R3
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R3_H2_R3

open EuclideanGeometry MvPolynomial
open scoped Classical BigOperators

def H1 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) → ∀ A : Finset (AffineSubspace ℝ ℝ²), (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) → ∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card + 1 ≤ S.card

def H2 : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℝ, (MvPolynomial.pderiv 1 F).totalDegree ≤ F.totalDegree

def H3 : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℝ, (MvPolynomial.pderiv 0 F).totalDegree ≤ F.totalDegree

def H4 : Prop :=
  (∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) → ∀ A : Finset (AffineSubspace ℝ ℝ²), (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) → ∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card + 1 ≤ S.card) →
  (∀ F : MvPolynomial (Fin 2) ℝ, (MvPolynomial.pderiv 1 F).totalDegree ≤ F.totalDegree) →
  (∀ F : MvPolynomial (Fin 2) ℝ, (MvPolynomial.pderiv 0 F).totalDegree ≤ F.totalDegree) →
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ W1 W2 W3 : Finset ℝ²,
  Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
  N ≤ (W1 ∪ W2 ∪ W3).card →
  NonCollinearFor 5 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²) →
  ∀ P : Finset (W1 × W2), η * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 2 ≤ P.card →
  (∀ ab ∈ P, ∃ z : W3, ∃ w : ℝ, w ≠ 0 ∧ w ≠ 1 ∧
  (z : ℝ²) = AffineMap.lineMap (ab.1 : ℝ²) (ab.2 : ℝ²) w ∧
  ∃ S : Finset W3, (η / 2) * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ S.card ∧
  ∀ c ∈ S, (c : ℝ²) ∉ line[ℝ, (ab.1 : ℝ²), (ab.2 : ℝ²)] ∧
  ∃ x : W1, ∃ y : W2, ∃ u v : ℝ,
  u ≠ 0 ∧ u ≠ 1 ∧ v ≠ 0 ∧ v ≠ 1 ∧
  (x : ℝ²) = AffineMap.lineMap (ab.2 : ℝ²) (c : ℝ²) u ∧
  (y : ℝ²) = AffineMap.lineMap (ab.1 : ℝ²) (c : ℝ²) v ∧
  w * u * (1 - v) + (1 - w) * (1 - u) * v = 0) →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
  c * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
  ((W1 ∪ W2 ∪ W3).filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R3.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R3_H2_R3
