import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R3
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R3_H2_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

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
  ∀ U0 U1 U2 : Finset ℝ², U0.card ≤ n → U1.card ≤ n → U2.card ≤ n →
  ∀ G : MvPolynomial (Fin 2) ℝ, Irreducible G → 4 ≤ G.totalDegree → G.totalDegree ≤ d →
  (∀ p ∈ U0, eval (fun i => p i) G = 0) →
  (∀ p ∈ U1, eval (fun i => p i) G = 0) →
  (∀ p ∈ U2, eval (fun i => p i) G = 0) →
  ∀ B : Finset (AffineSubspace ℝ ℝ²),
  (∀ L ∈ B, ∃ p0 ∈ U0, ∃ p1 ∈ U1, ∃ p2 ∈ U2,
  p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 ∧ L = line[ℝ, p0, p1] ∧ p2 ∈ L) →
  (B.card : ℝ) < η * (n : ℝ) ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R3.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R3_H2_R3
