import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R1

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R1_H2_R2

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

def H1 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4

def H2 : Prop :=
  ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ L₁ ∈ A, ∀ L₂ ∈ A, L₁ ≠ L₂ →
      ((S.filter (fun p => p ∈ L₁)) ∩ (S.filter (fun p => p ∈ L₂))).card ≤ 1

def H3 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∑ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4 * A.card

def H4 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
  (∀ p ∈ S, eval (fun i => p i) F = 0) →
  ∀ A : Finset (AffineSubspace ℝ ℝ²),
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
  ε * (n : ℝ) ^ 2 < (A.card : ℝ) →
  (∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4) →
  (∀ L₁ ∈ A, ∀ L₂ ∈ A, L₁ ≠ L₂ → ((S.filter (fun p => p ∈ L₁)) ∩ (S.filter (fun p => p ∈ L₂))).card ≤ 1) →
  ∑ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4 * A.card →
  ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 3 ∧
    {p : ℝ² | eval (fun i => p i) F = 0 ∧ eval (fun i => p i) P = 0}.Infinite

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R1.H2 := by
  intro h1 h2 h3 h4 d ε hε
  obtain ⟨N, hN⟩ := h4 d ε hε
  refine ⟨N, fun n hn S hSn h5 F hFi hF4 hFd hFS A hA hAcard => ?_⟩
  have hA4 : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun L hL => (hA L hL).1
  exact hN n hn S hSn h5 F hFi hF4 hFd hFS A hA hAcard (h1 S h5 A hA4) (h2 S A hA4) (h3 S h5 A hA4)

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R1_H2_R2
