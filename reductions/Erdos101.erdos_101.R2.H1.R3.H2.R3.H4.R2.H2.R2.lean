import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R2
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R2_H2_R2

open Finset
open scoped Classical
open SimpleGraph.TripartiteFromTriangles
open Finset EuclideanGeometry SimpleGraph.TripartiteFromTriangles

def H1 : Prop :=
  ∀ S : Finset ℝ², (linesWithPointsFor 4 (S : Set ℝ²)).Finite

def H2 : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℝ, (MvPolynomial.pderiv 0 F).totalDegree ≤ F.totalDegree

def H3 : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 2 ≤ F.totalDegree → F ≠ 0 ∧ 1 ≤ F.totalDegree

def H4 : Prop :=
  (∀ S : Finset ℝ², (linesWithPointsFor 4 (S : Set ℝ²)).Finite) →
  (∀ F : MvPolynomial (Fin 2) ℝ, (MvPolynomial.pderiv 0 F).totalDegree ≤ F.totalDegree) →
  (∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 2 ≤ F.totalDegree → F ≠ 0 ∧ 1 ≤ F.totalDegree) →
  ∀ η₀ ρ : ℝ, 0 < η₀ → 0 < ρ → ∃ C : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
  ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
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
  ∀ W ⊆ T₀, ρ*(S.card : ℝ)^2 ≤ W.card →
  let seen (W : Finset (S × S × S)) (p : S × S × S) :=
  (∃ z, (p.1,p.2.1,z) ∈ W) ∧ (∃ y, (p.1,y,p.2.2) ∈ W) ∧ (∃ x, (x,p.2.1,p.2.2) ∈ W)
  let gain (p : S × S × S) := a p.1 p.2.2 * d p.1 p.2.1 / b p.2.1 p.2.2
  let count (W : Finset (S × S × S)) (v : ℝˣ) :=
  ((univ : Finset (S × S × S)).filter fun p => seen W p ∧ gain p = v).card
  ∃ U ⊆ W, η * (S.card : ℝ)^2 ≤ U.card ∧ ∃ B : Finset (S × S × S),
  B.card ≤ C*U.card ∧ ∀ p, seen U p → count W (gain p) ≤ W.card → p ∈ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R2.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R2_H2_R2
