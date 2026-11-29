import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3_H2_R1
import Mathlib

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3_H2_R1_H2_R1

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical
open EuclideanGeometry Finset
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
  (∃ N : ℕ, ∀ T : Finset ℝ², N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    ∀ k : ℕ, 1 ≤ k → 2^(k^3) ≤ T.card → T.card < 2^((k+1)^3) →
    ∃ Bad ⊆ T.powersetCard (k^2), T.card*Bad.card^10 ≤ (T.card.choose (k^2))^10 ∧
    ∀ R ∈ T.powersetCard (k^2), R ∉ Bad → ∀ X ⊆ T \ R,
    (∀ v ∈ R, Set.InjOn (fun x : ℝ² => line[ℝ,v,x]) (X : Set ℝ²)) →
    ∀ F ⊆ X.powersetCard 2,
    (∀ e ∈ F, (T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))).card = 4 ∧
    T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²)) ⊆ X ∧
    ∀ v ∈ R, ∀ x ∈ e, line[ℝ,v,x] ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    F.card^10 < T.card^19)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3_H2_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3_H2_R1.H2
  convert h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3_H2_R1_H2_R1
