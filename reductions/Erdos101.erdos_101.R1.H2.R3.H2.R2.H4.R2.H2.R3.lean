import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R2
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R2_H2_R3

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

def H1 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) → ∀ A : Finset (AffineSubspace ℝ ℝ²), (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) → ∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card + 1 ≤ S.card

def H2 : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℝ, (MvPolynomial.pderiv 1 F).totalDegree ≤ F.totalDegree

def H3 : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℝ, (MvPolynomial.pderiv 0 F).totalDegree ≤ F.totalDegree

def H4 : Prop :=
  (∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) → ∀ A : Finset (AffineSubspace ℝ ℝ²), (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) → ∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card + 1 ≤ S.card) →
  (∀ F : MvPolynomial (Fin 2) ℝ, (MvPolynomial.pderiv 1 F).totalDegree ≤ F.totalDegree) →
  (∀ F : MvPolynomial (Fin 2) ℝ, (MvPolynomial.pderiv 0 F).totalDegree ≤ F.totalDegree) →
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ S U0 U1 U2 U3 : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
  U0 ⊆ S → U1 ⊆ S → U2 ⊆ S → U3 ⊆ S →
  Disjoint U0 U1 → Disjoint U0 U2 → Disjoint U0 U3 →
  Disjoint U1 U2 → Disjoint U1 U3 → Disjoint U2 U3 →
  η * (n : ℝ) ≤ U0.card → η * (n : ℝ) ≤ U1.card →
  η * (n : ℝ) ≤ U2.card → η * (n : ℝ) ≤ U3.card →
  ∀ G0 G1 G2 G3 : MvPolynomial (Fin 2) ℝ,
  Irreducible G0 → Irreducible G1 → Irreducible G2 → Irreducible G3 →
  3 ≤ G0.totalDegree → 3 ≤ G1.totalDegree → 3 ≤ G2.totalDegree → 3 ≤ G3.totalDegree →
  G0.totalDegree ≤ d → G1.totalDegree ≤ d → G2.totalDegree ≤ d → G3.totalDegree ≤ d →
  (∀ p ∈ U0, eval (fun i => p i) G0 = 0) → (∀ p ∈ U1, eval (fun i => p i) G1 = 0) →
  (∀ p ∈ U2, eval (fun i => p i) G2 = 0) → (∀ p ∈ U3, eval (fun i => p i) G3 = 0) →
  (∀ p ∈ U0, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧ ∀ q ∈ line[ℝ, x, y], eval (fun i => q i) G0 = 0) →
  (∀ p ∈ U1, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧ ∀ q ∈ line[ℝ, x, y], eval (fun i => q i) G1 = 0) →
  (∀ p ∈ U2, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧ ∀ q ∈ line[ℝ, x, y], eval (fun i => q i) G2 = 0) →
  (∀ p ∈ U3, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧ ∀ q ∈ line[ℝ, x, y], eval (fun i => q i) G3 = 0) →
  ∀ B : Finset (AffineSubspace ℝ ℝ²), η * (n : ℝ) ^ 2 ≤ B.card →
  (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ (U0.filter (· ∈ L)).card = 1 ∧
  (U1.filter (· ∈ L)).card = 1 ∧ (U2.filter (· ∈ L)).card = 1 ∧ (U3.filter (· ∈ L)).card = 1) →
  (∀ p ∈ U0 ∪ U1 ∪ U2 ∪ U3, η * (n : ℝ) ≤ (B.filter (fun L => p ∈ L)).card) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R2.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R2_H2_R3
