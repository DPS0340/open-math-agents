import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3
import Mathlib

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3_H3_R1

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
  (∀ ρ : ℝ, 0 < ρ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
 N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
 ∀ S1 S2 S3 : Finset ℝ²,
 S1 ⊆ S ∧ S2 ⊆ S ∧ S3 ⊆ S ∧
 Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 →
 ∀ T : Finset (S × S × S), ρ * (S.card : ℝ) ^ 2 ≤ T.card →
 (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
 (∀ e ∈ T, (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3 ∧
 line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
 (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
 (∀ y : S, (T.filter (fun e => e.2.1 = y)).card ≤ S.card) →
 ρ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ y : S, ((T.filter (fun e => e.2.1 = y)).card : ℝ) ^ 2 →
 12 * T.card ≤ S.card * S.card - S.card →
 ∃ U ⊆ T, η * (S.card : ℝ) ^ 2 ≤ U.card ∧
 ∃ h s : ℝ² → ℝˣ, (∀ x ∈ S, s x ≠ 1) ∧
 ∀ e ∈ U, ∀ t : ℝ,
 (e.2.2 : ℝ²) = (1 - t) • (e.1 : ℝ²) + t • (e.2.1 : ℝ²) →
 (h e.2.2 : ℝ) = (1 - (s e.1 : ℝ)) * (h e.1 : ℝ) + (s e.1 : ℝ) * (h e.2.1 : ℝ) ∧
 t * (h e.2.2 : ℝ) = (s e.1 : ℝ) * (h e.2.1 : ℝ))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3.H3 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3.H3
  convert h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3_H3_R1
