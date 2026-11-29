import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R3
import Mathlib

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R3_H3_R1

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical
open SimpleGraph.TripartiteFromTriangles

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
  (∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
 N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
 ∀ A : Finset (AffineSubspace ℝ ℝ²),
 (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
 δ * (S.card : ℝ) ^ 2 ≤ A.card →
 12 * A.card ≤ S.card * S.card - S.card →
 ∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card →
 (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1) →
 ∃ T : Finset (S × S × S), ∃ a b : (S × S × S) → ℝˣ, (ExplicitDisjoint T ∧
 (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
 (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
 line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
 (∃ c : ℝ² → Fin 3, ∀ e ∈ T, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
 (∀ e ∈ T, (a e : ℝ) + (b e : ℝ) = 1 ∧
 (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²))) ∧
 ρ * (S.card : ℝ) ^ 2 ≤ T.card ∧ (∀ x i j, Relation.EqvGen (fun p q : ℝ² × ℝˣ =>
 ∃ e ∈ T, (e.2.2 : ℝ²) = p.1 ∧ (e.1 : ℝ²) = q.1 ∧ a e = q.2 / p.2)
 (x, i) (x, j) → i = j))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R3.H3 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R3.H3
  convert h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R3_H3_R1
