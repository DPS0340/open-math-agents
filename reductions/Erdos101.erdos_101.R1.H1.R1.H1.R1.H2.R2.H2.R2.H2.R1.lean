import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R2
import Mathlib

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R2_H2_R1

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical
open EuclideanGeometry MvPolynomial
open scoped Classical BigOperators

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
  (∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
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
    w * u * (1 - v) + (1 - w) * (1 - u) * v ≠ 0) →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
    c * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
    ((W1 ∪ W2 ∪ W3).filter (fun p => eval (fun i => p i) F = 0)).card)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R2.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R2.H2
  convert h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R2_H2_R1
