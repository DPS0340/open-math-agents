import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R3
import Mathlib

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R3_H2_R1

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical
open SimpleGraph.TripartiteFromTriangles
open EuclideanGeometry MvPolynomial SimpleGraph SimpleGraph.TripartiteFromTriangles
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
  (∀ δ : ℝ, 0 < δ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ W1 W2 W3 : Finset ℝ²,
    Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
    N ≤ (W1 ∪ W2 ∪ W3).card →
    NonCollinearFor 5 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²) →
    (5 ≤ (W1 ∪ W2 ∪ W3 : Finset ℝ²).card → (linesWithPointsFor 4 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²)).ncard ≤
    (linesWithPointsFor 2 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²)).ncard) →
    ∀ C : Finset (W1 × W2 × W3),
    δ * ((W1 ∪ W2 ∪ W3).card : ℝ)^3 ≤ C.card →
    (∀ e ∈ C, (e.2.2 : ℝ²) ∉ line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∧
    ∃ x : W1, ∃ y : W2, ∃ z : W3,
    (x : ℝ²) ∈ line[ℝ,(e.2.1 : ℝ²),(e.2.2 : ℝ²)] ∧
    (y : ℝ²) ∈ line[ℝ,(e.1 : ℝ²),(e.2.2 : ℝ²)] ∧
    (z : ℝ²) ∈ line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∧
    (z : ℝ²) ∉ line[ℝ,(x : ℝ²),(y : ℝ²)]) →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
    c * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
    ((W1 ∪ W2 ∪ W3).filter (fun p => eval (fun i => p i) F = 0)).card)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R3.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R3.H2
  convert h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R3_H2_R1
