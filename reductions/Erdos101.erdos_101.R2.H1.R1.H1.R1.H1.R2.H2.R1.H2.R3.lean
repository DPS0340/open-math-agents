import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1_H2_R3

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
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
  ∀ μ : ℝ, 0 < μ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
  N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ (T : Finset (S × S × S)) (g : S × S → ℝˣ) (b : (S × S × S) → ℝˣ),
  ExplicitDisjoint T →
  (T : Set (S × S × S)).InjOn (fun e ↦ line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)]) →
  (∀ e∈T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
  line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  (∃ c : ℝ² → Fin 3, ∀ e∈T, c e.1=0 ∧ c e.2.1=1 ∧ c e.2.2=2) →
  (∀ e∈T, (g (e.1,e.2.2) : ℝ)+(b e : ℝ)=1 ∧
  (e.2.2 : ℝ²)=(g (e.1,e.2.2) : ℝ) • (e.1 : ℝ²)+(b e : ℝ) • (e.2.1 : ℝ²)) →
  μ*(S.card : ℝ)^2 ≤ T.card →
  let E := T.image (fun e ↦ (e.1,e.2.2))
  let B := (E ×ˢ E).filter (fun p ↦ p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
  (p.1.1,p.2.2)∈E ∧ (p.2.1,p.1.2)∈E)
  let d := fun p : (S × S) × (S × S) ↦ g p.1*g p.2/(g (p.1.1,p.2.2)*g (p.2.1,p.1.2))
  η*(B.card : ℝ)^2 ≤ (((B ×ˢ B).filter (fun p ↦ d p.1=d p.2)).card : ℝ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1_H2_R3
