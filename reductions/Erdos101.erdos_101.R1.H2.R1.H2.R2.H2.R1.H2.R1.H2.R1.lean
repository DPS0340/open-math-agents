import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical
open EuclideanGeometry MvPolynomial
open scoped Classical

def H1 : Prop :=
  ∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 0 = c) → Collinear ℝ S

def H2 : Prop :=
  ∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 1 = c) → Collinear ℝ S

def H3 : Prop :=
  ∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 0 - p 1 = c) → Collinear ℝ S

def H4 : Prop :=
  (∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 0 = c) → Collinear ℝ S) →
  (∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 1 = c) → Collinear ℝ S) →
  (∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 0 - p 1 = c) → Collinear ℝ S) →
  (∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S X Y Z : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
    (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
    (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
    X ⊆ S → Y ⊆ S → Z ⊆ S →
    η * (n : ℝ) ≤ X.card → η * (n : ℝ) ≤ Y.card → η * (n : ℝ) ≤ Z.card →
    ∀ F G H : MvPolynomial (Fin 2) ℝ,
    Irreducible F → Irreducible G → Irreducible H →
    ¬ Associated F G → ¬ Associated F H → ¬ Associated G H →
    2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
    F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
    (∀ p ∈ X, eval (fun i => p i) F = 0) →
    (∀ p ∈ Y, eval (fun i => p i) G = 0) →
    (∀ p ∈ Z, eval (fun i => p i) H = 0) →
    ∀ B : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ B, (∃ x ∈ X, ∃ y ∈ Y, ∃ z ∈ Z,
    x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ line[ℝ, x, y] = L ∧ z ∈ L) ∧
    ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
    (∀ p ∈ X, η * (n : ℝ) ≤ (B.filter (fun L => p ∈ L)).card) →
    (∀ p ∈ Y, η * (n : ℝ) ≤ (B.filter (fun L => p ∈ L)).card) →
    (∀ p ∈ Z, η * (n : ℝ) ≤ (B.filter (fun L => p ∈ L)).card) →
    (B.card : ℝ) ≤ η * (n : ℝ) ^ 2)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1_H2_R1.H2
  convert h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1
