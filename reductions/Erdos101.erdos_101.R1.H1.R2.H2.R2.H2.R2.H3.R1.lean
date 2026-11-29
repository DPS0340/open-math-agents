import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R2
import Mathlib

namespace OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R2_H3_R1

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical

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
 ∀ S W0 W1 W2 W3 : Finset ℝ², N ≤ S.card →
 W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
 Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
 Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
 NonCollinearFor 5 (S : Set ℝ²) →
 η * S.card ≤ W0.card → η * S.card ≤ W1.card →
 η * S.card ≤ W2.card → η * S.card ≤ W3.card →
 ∀ B : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ) ^ 2 ≤ B.card →
 (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
 (W0.filter (fun p => p ∈ L)).card = 1 ∧
 (W1.filter (fun p => p ∈ L)).card = 1 ∧
 (W2.filter (fun p => p ∈ L)).card = 1 ∧
 (W3.filter (fun p => p ∈ L)).card = 1) →
 (∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, η * S.card ≤ (B.filter (fun L => p ∈ L)).card) →
 ∀ t : ℝ, (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 + t * p 1 ≠ q 0 + t * q 1) →
 (η ^ 3 / 2) * (S.card : ℝ) ^ 3 ≤
 (((B ×ˢ B).filter (fun P => P.1 ≠ P.2 ∧ ∃ p ∈ W0, p ∈ P.1 ∧ p ∈ P.2)).card : ℝ) →
 (∑ p ∈ W0, (B.filter (fun L => p ∈ L)).card) = B.card →
 (∑ p ∈ W1, (B.filter (fun L => p ∈ L)).card) = B.card →
 (∑ p ∈ W2, (B.filter (fun L => p ∈ L)).card) = B.card →
 (η ^ 3 / 2) * (S.card : ℝ) ^ 3 ≤
 (((B ×ˢ B).filter (fun P => P.1 ≠ P.2 ∧ ∃ p ∈ W1, p ∈ P.1 ∧ p ∈ P.2)).card : ℝ) →
 ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
 c * S.card ≤ (W0.filter (fun p => eval (fun i => p i) F = 0)).card)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R2.H3 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R2.H3
  convert h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R2_H3_R1
