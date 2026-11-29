import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R3_H3_R1
import Mathlib

namespace OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R3_H3_R1_H2_R1

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical
open EuclideanGeometry Finset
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
  (∀ ρ : ℝ, 0 < ρ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S V0 V1 V2 V3 : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    V0 ∪ V1 ∪ V2 ∪ V3 ⊆ S → [V0, V1, V2, V3].Pairwise Disjoint →
    ∀ (A : Finset (AffineSubspace ℝ ℝ²)) (x y z : AffineSubspace ℝ ℝ² → ℝ²),
    ρ * (S.card : ℝ) ^ 2 ≤ A.card →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    x L ∈ V0 ∧ x L ∈ L ∧ y L ∈ V1 ∧ y L ∈ L ∧ z L ∈ V2 ∧ z L ∈ L ∧
    (∃ w ∈ V3, w ∈ L) ∧ (x L) 0 ≠ (y L) 0) →
    ∀ P Q : ℝ² → ℝ,
    (∀ L ∈ A, P (y L) ≠ 0 ∧ Q (z L) ≠ 0 ∧ Q (z L) - P (y L) ≠ 0 ∧
    Q (z L) • z L - P (y L) • y L = (Q (z L) - P (y L)) • x L) →
    let diff := fun L : AffineSubspace ℝ ℝ² =>
    (Q (z L), Q (z L) • z L) - (P (y L), P (y L) • y L)
    c * (S.card : ℝ) ^ 3 ≤
    ((∑ L ∈ A, (A.filter (fun M => diff M = diff L)).card : ℕ) : ℝ))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R3_H3_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R3_H3_R1.H2
  convert h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R3_H3_R1_H2_R1
