import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R1
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R1_H2_R3

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical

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
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
  (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
  (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
  ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
  (∀ p ∈ S, eval (fun i => p i) F = 0) →
  (∀ p ∈ S, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
  ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) F = 0) →
  ∀ A : Finset (AffineSubspace ℝ ℝ²),
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
  ∃ q : ℝ², q ∈ L ∧ eval (fun i => q i) F ≠ 0) →
  12 * A.card ≤ S.card * S.card - S.card →
  ∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card →
  (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1) →
  (A.card : ℝ) ≤ ε * (n : ℝ) ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R1.H2 := by
  intro h1 h2 h3 h4 _
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R1_H2_R3
