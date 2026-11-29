import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1_H3_R1
import Mathlib

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1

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
  (∀ d : ℕ, ∃ K : ℕ, ∀ n : ℕ, ∀ G0 G1 G2 : MvPolynomial (Fin 2) ℝ,
    Irreducible (G0.map (algebraMap ℝ ℂ)) →
    Irreducible (G1.map (algebraMap ℝ ℂ)) →
    Irreducible (G2.map (algebraMap ℝ ℂ)) →
    2 ≤ G0.totalDegree → G0.totalDegree ≤ d →
    2 ≤ G1.totalDegree → G1.totalDegree ≤ d →
    2 ≤ G2.totalDegree → G2.totalDegree ≤ d →
    ¬ (Associated G0 G1 ∧ Associated G0 G2 ∧ G0.totalDegree = 3) →
    ∀ S0 S1 S2 : Finset ℝ²,
    S0.card ≤ n → S1.card ≤ n → S2.card ≤ n →
    Disjoint S0 S1 → Disjoint S0 S2 → Disjoint S1 S2 →
    (∀ p ∈ S0, eval (fun i => p i) G0 = 0) →
    (∀ p ∈ S1, eval (fun i => p i) G1 = 0) →
    (∀ p ∈ S2, eval (fun i => p i) G2 = 0) →
    ((S0 ×ˢ (S1 ×ˢ S2)).filter (fun ⟨p, q, r⟩ =>
    (q 0 - p 0) * (r 1 - p 1) = (q 1 - p 1) * (r 0 - p 0))).card ^ 6 ≤ K * n ^ 11)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1_H3_R1.H2
  convert h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1
