import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R1_H2_R1

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical
open SimpleGraph.TripartiteFromTriangles
open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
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
  (∀ ρ : ℝ, 0 < ρ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ (T₁ : Finset (S × S × S)) (a b : (S × S × S) → ℝˣ),
    (ExplicitDisjoint T₁ ∧
    (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
    (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
    line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
    (∃ c : ℝ² → Fin 3, ∀ e ∈ T₁, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
    (∀ e ∈ T₁, (a e : ℝ) + (b e : ℝ) = 1 ∧
    (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²))) →
    (ρ / 2) * (S.card : ℝ) ^ 2 ≤ T₁.card →
    (∀ e ∈ T₁,
    (ρ / 6) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.1 = e.1)).card ∧
    (ρ / 6) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.1 = e.2.1)).card ∧
    (ρ / 6) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.2 = e.2.2)).card) →
    (∃ A : ℝ² → ℝˣ, ∀ e ∈ T₁, A (e.1 : ℝ²) = A (e.2.2 : ℝ²) * a e) →
    ∃ U ⊆ T₁, η * (S.card : ℝ) ^ 2 ≤ U.card ∧
    ∃ B : ℝ² → ℝˣ, ∀ e ∈ U, B (e.2.1 : ℝ²) = B (e.1 : ℝ²) * (b e / a e))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R1.H2
  first | exact h4 h1 h2 h3 | convert h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R1_H2_R1
