import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R3

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

def H1 : Prop :=
  ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
    ∀ L ∈ A, ∃ m b : ℝ, ∀ p ∈ S, p ∈ L → p 1 = m * p 0 + b

def H2 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
      ∀ L₁ ∈ A, ∀ L₂ ∈ A, L₁ ≠ L₂ →
        ∀ m₁ b₁ m₂ b₂ : ℝ,
          (∀ p ∈ S, p ∈ L₁ → p 1 = m₁ * p 0 + b₁) →
          (∀ p ∈ S, p ∈ L₂ → p 1 = m₂ * p 0 + b₂) →
          ∀ p ∈ S, p ∈ L₁ → p ∈ L₂ → m₁ ≠ m₂

def H3 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
      ∀ L ∈ A, ∃ p₁ ∈ S, ∃ p₂ ∈ S, ∃ p₃ ∈ S, ∃ p₄ ∈ S,
        p₁ ∈ L ∧ p₂ ∈ L ∧ p₃ ∈ L ∧ p₄ ∈ L ∧
        p₁ 0 < p₂ 0 ∧ p₂ 0 < p₃ 0 ∧ p₃ 0 < p₄ 0

def H4 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²), δ * (S.card : ℝ) ^ 2 ≤ A.card →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
      (∀ L ∈ A, (∃ m b : ℝ, ∀ p ∈ S, p ∈ L → p 1 = m * p 0 + b) ∧
        (∃ p₁ ∈ S, ∃ p₂ ∈ S, ∃ p₃ ∈ S, ∃ p₄ ∈ S, p₁ ∈ L ∧ p₂ ∈ L ∧ p₃ ∈ L ∧ p₄ ∈ L ∧
          p₁ 0 < p₂ 0 ∧ p₂ 0 < p₃ 0 ∧ p₃ 0 < p₄ 0)) →
      (∀ L₁ ∈ A, ∀ L₂ ∈ A, L₁ ≠ L₂ → ∀ m₁ b₁ m₂ b₂ : ℝ,
        (∀ p ∈ S, p ∈ L₁ → p 1 = m₁ * p 0 + b₁) → (∀ p ∈ S, p ∈ L₂ → p 1 = m₂ * p 0 + b₂) →
        ∀ p ∈ S, p ∈ L₁ → p ∈ L₂ → m₁ ≠ m₂) →
      ∃ T : Finset (S × S × S), ∃ a b : (S × S × S) → ℝˣ, (ExplicitDisjoint T ∧
        (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
        (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
        (∃ c : ℝ² → Fin 3, ∀ e ∈ T, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
        (∀ e ∈ T, (a e : ℝ) + (b e : ℝ) = 1 ∧
          (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²))) ∧
        ρ * (S.card : ℝ) ^ 2 ≤ T.card ∧ (∀ x i j, Relation.EqvGen (fun p q : ℝ² × ℝˣ =>
          ∃ e ∈ T, (e.2.2 : ℝ²) = p.1 ∧ (e.1 : ℝ²) = q.1 ∧ a e = q.2 / p.2)
          (x, i) (x, j) → i = j)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 δ hδ
  obtain ⟨ρ, hρ, N, hN⟩ := h4 δ hδ
  refine ⟨ρ, hρ, N, fun S hSN h5 A hAcard hA => ?_⟩
  exact hN S hSN h5 A hAcard hA (fun L hL => ⟨h1 S A hA L hL, h3 S h5 A hA L hL⟩) (h2 S h5 A hA)

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R3
