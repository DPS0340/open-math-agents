import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1
import Mathlib

namespace OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1_H4_R1

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical
open EuclideanGeometry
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
  (∀ ρ : ℝ, 0 < ρ → 16 * ρ ≤ 1 → ∀ s : Fin 3, ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ W0 W1 W2 W3 : Finset ℝ²,
    W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
    Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
    Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
    ρ * S.card ≤ W0.card → ρ * S.card ≤ W1.card →
    ρ * S.card ≤ W2.card → ρ * S.card ≤ W3.card →
    ∀ A'' : Finset (AffineSubspace ℝ ℝ²), ρ * (S.card : ℝ) ^ 2 ≤ A''.card →
    (∀ L ∈ A'', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    (W0.filter (fun p => p ∈ L)).card = 1 ∧
    (W1.filter (fun p => p ∈ L)).card = 1 ∧
    (W2.filter (fun p => p ∈ L)).card = 1 ∧
    (W3.filter (fun p => p ∈ L)).card = 1) →
    (∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, ρ * S.card ≤ (A''.filter (fun L => p ∈ L)).card) →
    (∀ L ∈ A'', ∀ x ∈ W0, ∀ y ∈ W1, ∀ z ∈ W2, x ∈ L → y ∈ L → z ∈ L →
    ∀ t : ℝ, z = (1 - t) • x + t • y →
    (s = 0 ∧ t < 0) ∨ (s = 1 ∧ 0 < t ∧ t < 1) ∨ (s = 2 ∧ 1 < t)) →
    ∃ B ⊆ A'', η * (S.card : ℝ) ^ 2 ≤ B.card ∧
    ∃ K : Finset ℝ, K.card ≤ k ∧
    ∀ L1 ∈ B, ∀ L2 ∈ B, ∀ L3 ∈ B,
    L1 ≠ L2 → L1 ≠ L3 → L2 ≠ L3 →
    ∀ x ∈ W0, ∀ y ∈ W1, ∀ z ∈ W2, ∀ w1 ∈ W2, ∀ w2 ∈ W1, ∀ w3 ∈ W0,
    w1 ≠ z → w2 ≠ y → w3 ≠ x →
    x ∈ L1 → y ∈ L1 → w1 ∈ L1 →
    x ∈ L2 → w2 ∈ L2 → z ∈ L2 →
    w3 ∈ L3 → y ∈ L3 → z ∈ L3 →
    ∀ t1 t2 t3 : ℝ,
    w1 = (1 - t1) • x + t1 • y →
    z = (1 - t2) • x + t2 • w2 →
    z = (1 - t3) • w3 + t3 • y →
    Real.log ((1 - t2) * (t1 / (1 - t1)) / t3) ∈ K)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1.H4 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1.H4
  convert h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1_H4_R1
