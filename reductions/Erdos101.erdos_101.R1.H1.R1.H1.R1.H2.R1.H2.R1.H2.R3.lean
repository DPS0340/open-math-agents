import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R3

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
  ∀ β : ℝ, 0 < β → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ U1 U2 U3 : Finset ℝ²,
  Disjoint U1 U2 → Disjoint U1 U3 → Disjoint U2 U3 →
  N ≤ (U1 ∪ U2 ∪ U3).card →
  NonCollinearFor 5 ((U1 ∪ U2 ∪ U3 : Finset ℝ²) : Set ℝ²) →
  ∀ E : Finset (ℝ² × ℝ² × ℝ²),
  β * ((U1 ∪ U2 ∪ U3).card : ℝ) ^ 2 ≤ E.card →
  (∀ e ∈ E, e.1 ∈ U1 ∧ e.2.1 ∈ U2 ∧ e.2.2 ∈ U3 ∧
  e.1 0 < e.2.1 0 ∧ e.2.1 0 < e.2.2 0 ∧
  (e.2.1 0 - e.1 0) * (e.2.2 1 - e.1 1) =
  (e.2.1 1 - e.1 1) * (e.2.2 0 - e.1 0)) →
  (E : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => (e.1, e.2.1)) →
  (E : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => (e.1, e.2.2)) →
  (E : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => (e.2.1, e.2.2)) →
  (∀ p ∈ U1, β * ((U1 ∪ U2 ∪ U3).card : ℝ) ≤
  ((E.filter (fun e => e.1 = p)).card : ℝ)) →
  (∀ q ∈ U2, β * ((U1 ∪ U2 ∪ U3).card : ℝ) ≤
  ((E.filter (fun e => e.2.1 = q)).card : ℝ)) →
  (∀ r ∈ U3, β * ((U1 ∪ U2 ∪ U3).card : ℝ) ≤
  ((E.filter (fun e => e.2.2 = r)).card : ℝ)) →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
  c * ((U1 ∪ U2 ∪ U3).card : ℝ) ≤
  ((U1 ∪ U2 ∪ U3).filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R3
