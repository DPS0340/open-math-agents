import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R3_H3_R1
import Mathlib

namespace OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R3_H3_R1_H4_R1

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
  (∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ G0 G1 G2 : MvPolynomial (Fin 2) ℝ,
    Irreducible (G0.map (algebraMap ℝ ℂ)) →
    Irreducible (G1.map (algebraMap ℝ ℂ)) →
    Irreducible (G2.map (algebraMap ℝ ℂ)) →
    2 ≤ G0.totalDegree → G0.totalDegree ≤ d →
    2 ≤ G1.totalDegree → G1.totalDegree ≤ d →
    2 ≤ G2.totalDegree → G2.totalDegree ≤ d →
    ¬ (Associated G0 G1 ∧ Associated G0 G2 ∧ G0.totalDegree = 3) →
    ∀ S0 S1 S2 : Finset ℝ²,
    S0.card ≤ n → S1.card ≤ n → S2.card ≤ n →
    (¬ Associated G0 G1 → Disjoint S0 S1) →
    (¬ Associated G0 G2 → Disjoint S0 S2) →
    (¬ Associated G1 G2 → Disjoint S1 S2) →
    (∀ p ∈ S0, eval (fun i => p i) G0 = 0 ∧
    (eval (fun i => p i) (pderiv 0 G0) ≠ 0 ∨ eval (fun i => p i) (pderiv 1 G0) ≠ 0)) →
    (∀ p ∈ S1, eval (fun i => p i) G1 = 0 ∧
    (eval (fun i => p i) (pderiv 0 G1) ≠ 0 ∨ eval (fun i => p i) (pderiv 1 G1) ≠ 0)) →
    (∀ p ∈ S2, eval (fun i => p i) G2 = 0 ∧
    (eval (fun i => p i) (pderiv 0 G2) ≠ 0 ∨ eval (fun i => p i) (pderiv 1 G2) ≠ 0)) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A,
    (∃ p ∈ S0, ∃ q ∈ S1, ∃ r ∈ S2,
    p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ L = line[ℝ, p, q] ∧ r ∈ L) ∧
    (∀ p ∈ S0 ∪ S1 ∪ S2, ∀ q ∈ S0 ∪ S1 ∪ S2, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0)) →
    (A.card : ℝ) ≤ ε * (n : ℝ) ^ 2
    /- ### Section 1: Degree additivity and UFD factorization in `ℝ[X, Y]` -/)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R3_H3_R1.H4 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R3_H3_R1.H4
  convert h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R3_H3_R1_H4_R1
