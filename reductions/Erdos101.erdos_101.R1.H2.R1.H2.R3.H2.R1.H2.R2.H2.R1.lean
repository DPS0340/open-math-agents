import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1_H2_R2
import Mathlib

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1_H2_R2_H2_R1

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
    ∀ F G H : MvPolynomial (Fin 2) ℝ,
    Irreducible F → Irreducible G → Irreducible H → ¬ Associated F G →
    2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
    F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
    ∀ U V W : Finset ℝ², U.card ≤ n → V.card ≤ n → W.card ≤ n →
    Disjoint U V → NonCollinearFor 5 ((U ∪ V ∪ W : Finset ℝ²) : Set ℝ²) →
    (5 ≤ (U ∪ V ∪ W : Finset ℝ²).card → (linesWithPointsFor 4 ((U ∪ V ∪ W : Finset ℝ²) : Set ℝ²)).ncard ≤
    (linesWithPointsFor 2 ((U ∪ V ∪ W : Finset ℝ²) : Set ℝ²)).ncard) →
    (∀ x ∈ U, eval (fun i => x i) F = 0) →
    (∀ y ∈ V, eval (fun i => y i) G = 0) →
    (∀ z ∈ W, eval (fun i => z i) H = 0) →
    ((((U ×ˢ U) ×ˢ (V ×ˢ V)).filter (fun q =>
    q.1.1 0 ≠ q.2.1 0 ∧ q.1.2 0 ≠ q.2.2 0 ∧
    q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
    line[ℝ, q.1.1, q.2.1] ≠ line[ℝ, q.1.2, q.2.2] ∧
    ∃ z ∈ W, z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
    z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])).card : ℝ) ≤ η * (n : ℝ) ^ 3)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1_H2_R2.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1_H2_R2.H2
  convert h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1_H2_R2_H2_R1
