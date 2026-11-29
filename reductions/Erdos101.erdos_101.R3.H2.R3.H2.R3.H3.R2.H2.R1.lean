import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2
import Mathlib

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H2_R1

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical
open EuclideanGeometry Finset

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
  (∀ c C : ℕ, 6 ≤ c →
    ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) →
    B ⊆ T → B.card ^ 2 ≤ C * T.card →
    K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
    ∀ W : ℝ² → Finset ℝ²,
    (∀ p ∈ T \ B, (W p).card = 4 ∧ ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
    W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
    line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
    let Δ := ((T \ B).powersetCard 3).filter (fun s : Finset ℝ² =>
    ¬ Collinear ℝ (s : Set ℝ²) ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
    line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
    (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
    (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
    p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))
    ∀ v ∈ T \ B, 3 * T.card ^ 2 ≤ c * (Δ.filter (fun s => v ∈ s)).card →
    T.card < 2 * ((T \ B).filter (fun p => p ≠ v ∧
    line[ℝ, v, p] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card →
    c ^ 2 * ∑ u ∈ T \ B, (Δ.filter (fun s => u ∈ s)).card ^ 2 < 9 * T.card ^ 5)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2.H2
  convert h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H2_R1
