import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R2
import Mathlib

/-!
# Auxiliary Structural Decomposition (`R3`) for `Erdos101.erdos_101.R1.H2.R3.H2.R2.H4`
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R3

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical
open Finset

/-- First unconditional invariant (`H1`). -/
def H1 : Prop :=
  ∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),
  (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
  (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card

/-- Second unconditional invariant (`H2`). -/
def H2 : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
  ∀ (p₀ v : ℝ²) (t₀ : ℝ), MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
  ∀ R : Finset ℝ, (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d

/-- Target step equipped with `H1` and `H2` (`H3`). -/
def H3 : Prop :=
  (∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),
  (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
  (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card) →
  (∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
  ∀ (p₀ v : ℝ²) (t₀ : ℝ), MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
  ∀ R : Finset ℝ, (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d) →
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ S U0 U1 U2 U3 : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
  U0 ⊆ S → U1 ⊆ S → U2 ⊆ S → U3 ⊆ S →
  Disjoint U0 U1 → Disjoint U0 U2 → Disjoint U0 U3 →
  Disjoint U1 U2 → Disjoint U1 U3 → Disjoint U2 U3 →
  ∀ G0 G1 G2 G3 : MvPolynomial (Fin 2) ℝ,
  Irreducible G0 → Irreducible G1 → Irreducible G2 → Irreducible G3 →
  G0.totalDegree ≤ d → G1.totalDegree ≤ d → G2.totalDegree ≤ d → G3.totalDegree ≤ d →
  (∀ p ∈ U0, eval (fun i => p i) G0 = 0) →
  (∀ p ∈ U1, eval (fun i => p i) G1 = 0) →
  (∀ p ∈ U2, eval (fun i => p i) G2 = 0) →
  (∀ p ∈ U3, eval (fun i => p i) G3 = 0) →
  (∀ p ∈ U0, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
  ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) G0 = 0) →
  (∀ p ∈ U1, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
  ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) G1 = 0) →
  (∀ p ∈ U2, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
  ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) G2 = 0) →
  (∀ p ∈ U3, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
  ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) G3 = 0) →
  ∀ B : Finset (AffineSubspace ℝ ℝ²), η * (n : ℝ) ^ 2 ≤ (B.card : ℝ) →
  (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
  (U0.filter (fun p => p ∈ L)).card = 1 ∧
  (U1.filter (fun p => p ∈ L)).card = 1 ∧
  (U2.filter (fun p => p ∈ L)).card = 1 ∧
  (U3.filter (fun p => p ∈ L)).card = 1) →
  (∀ p ∈ U0 ∪ U1 ∪ U2 ∪ U3, η * (n : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ)) →
  False

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2.H4 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R3
