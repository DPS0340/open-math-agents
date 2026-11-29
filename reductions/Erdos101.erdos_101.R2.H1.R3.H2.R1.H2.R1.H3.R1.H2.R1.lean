import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1_H3_R1_H2_R1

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
  (∀ η₀ : ℝ, 0 < η₀ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ F : Finset (S × S × S), ExplicitDisjoint F → η₀ * (S.card : ℝ) ^ 2 ≤ F.card →
    (F : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
    (∀ e ∈ F, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
    line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 1 ∧
    (e.1 : ℝ²) 0 - (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 0 - (e.2.1 : ℝ²) 1) →
    (∀ e ∈ F, (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
    let c : S → ℝ := fun s => (s : ℝ²) 0
    ∃ U ⊆ F, η * (S.card : ℝ) ^ 2 ≤ U.card ∧ ∃ K : Finset ℝˣ, K.card ≤ k ∧
    ∀ M : Finset (Finset (S × S × S)), (M : Set (Finset (S × S × S))).Pairwise Disjoint →
    (∀ E ∈ M, E ⊆ U ∧ ∃ x y z p q r : S,
    E = {(x, y, p), (x, q, z), (r, y, z)} ∧ (x, y, z) ∉ F ∧
    (c q - c z) / (c q - c x) * ((c p - c x) / (c y - c p)) /
    ((c z - c r) / (c y - c r)) ∉ K.image (fun u : ℝˣ => (u : ℝ))) →
    6 * M.card ≤ U.card)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1_H3_R1.H2
  convert h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1_H3_R1_H2_R1
