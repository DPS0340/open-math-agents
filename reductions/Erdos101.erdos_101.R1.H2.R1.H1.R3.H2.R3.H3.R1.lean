import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R3
import Mathlib

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R3_H3_R1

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
  (∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
 ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
 (∀ A : Finset (AffineSubspace ℝ ℝ²), (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
 12 * A.card ≤ S.card * S.card - S.card) →
 ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
 (∀ p ∈ S, eval (fun i => p i) F = 0) →
 (∀ (p₀ v : ℝ²) (t₀ : ℝ), eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
 ∀ R : Finset ℝ, (R.filter (fun t : ℝ => eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d) →
 ε * (n : ℝ)^2 < ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) →
 ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 3 ∧
 {p : ℝ² | eval (fun i => p i) F = 0 ∧ eval (fun i => p i) P = 0}.Infinite)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R3.H3 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R3.H3
  convert h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R3_H3_R1
