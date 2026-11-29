import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R1
import Mathlib

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R1_H2_R1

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
  (∀ τ : ℝ, 0 < τ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ W1 W2 W3 : Finset ℝ²,
    Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
    N ≤ (W1 ∪ W2 ∪ W3).card →
    NonCollinearFor 5 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²) →
    ∀ U : Finset (ℝ² × ℝ² × ℝ²), U.Nonempty →
    (∀ e ∈ U, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1]) →
    (U : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]) →
    (∀ e ∈ U, ∀ p ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²),
    τ * (W1 ∪ W2 ∪ W3).card ≤ (U.filter fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2).card) →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
    c * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
    ((W1 ∪ W2 ∪ W3).filter (fun p => eval (fun i => p i) F = 0)).card)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R1.H2
  convert h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R1_H2_R1
