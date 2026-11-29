import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R1
import Mathlib

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R1_H2_R1

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical
open SimpleGraph.TripartiteFromTriangles
open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset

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
  (∀ η₀ : ℝ, 0 < η₀ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
    (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
    ∀ T₀ : Finset (S × S × S), ExplicitDisjoint T₀ → η₀ * (S.card : ℝ) ^ 2 ≤ T₀.card →
    (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
    (∀ e ∈ T₀, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
    line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ a b d : S → S → ℝˣ,
    (∀ e ∈ T₀, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
    (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
    d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
    (∀ e ∈ T₀,
    (1 : ℝ) + (d e.1 e.2.1 : ℝ) ≠ 0 ∧
    (a e.1 e.2.2 : ℝ) * (1 + (d e.1 e.2.1 : ℝ)) = 1 ∧
    (e.2.2 : ℝ²) - (e.1 : ℝ²) = (b e.2.1 e.2.2 : ℝ) • ((e.2.1 : ℝ²) - (e.1 : ℝ²))) →
    (∀ x : S, (T₀.filter (fun e => e.1 = x)).card ≤ S.card) →
    η₀ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ x : S, ((T₀.filter (fun e => e.1 = x)).card : ℝ) ^ 2 →
    (∃ y₀ : S,
    η₀ * S.card ≤ (T₀.filter (fun e => e.2.1 = y₀)).card ∧
    ((T₀.filter (fun e => e.2.1 = y₀)).image (fun e => e.1)).card =
    (T₀.filter (fun e => e.2.1 = y₀)).card) →
    ∃ T : Finset (S × S × S), T ⊆ T₀ ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
    ∃ K : Finset ℝˣ, K.card ≤ k ∧ ∀ x y z, (∃ w, (x, y, w) ∈ T) →
    (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) → a x z * d x y / b y z ∈ K)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R1.H2
  convert h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R1_H2_R1
