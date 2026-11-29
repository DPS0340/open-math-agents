import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R2

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped Classical

def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ W : Finset ℝ², 1 ≤ W.card →
    ∀ A : Finset (AffineSubspace ℝ ℝ²), η * (W.card : ℝ) ^ 2 ≤ A.card →
    A.Nonempty

def H2 : Prop :=
  ∀ B : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²), A.Nonempty →
    (∀ L ∈ A, ∃ S16 : Finset ℝ², S16 ⊆ B ∧ S16.card = 16) →
    16 ≤ B.card

def H3 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * A.card ≤ S.card * (S.card - 1)

def H4 : Prop :=
  ∀ C : ℕ, ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
  ∀ W B : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
  B ⊆ W → (B.card : ℝ)^2 ≤ (C : ℝ) * W.card →
  ∀ A : Finset (AffineSubspace ℝ ℝ²), η * (W.card : ℝ)^2 ≤ A.card →
  A.Nonempty → 16 ≤ B.card → 12 * A.card ≤ W.card * (W.card - 1) →
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ (∀ q ∈ B, q ∉ L) ∧
    (¬ ∃ p ∈ W, ∃ q ∈ W, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0) ∧
    ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B, ∃ p₄ ∈ W \ B,
      ({p₁, p₂, p₃, p₄} : Finset ℝ²).card = 4 ∧ p₁ ∈ L ∧ p₂ ∈ L ∧ p₃ ∈ L ∧ p₄ ∈ L ∧
      ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ a₄ b₄ c₄ d₄ : ℝ²,
        ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²) ⊆ B ∧
        ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²).card = 16 ∧
        line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ p₁ ∈ line[ℝ, a₁, b₁] ∧ p₁ ∈ line[ℝ, c₁, d₁] ∧
        line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ p₂ ∈ line[ℝ, a₂, b₂] ∧ p₂ ∈ line[ℝ, c₂, d₂] ∧
        line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ p₃ ∈ line[ℝ, a₃, b₃] ∧ p₃ ∈ line[ℝ, c₃, d₃] ∧
        line[ℝ, a₄, b₄] ≠ line[ℝ, c₄, d₄] ∧ p₄ ∈ line[ℝ, a₄, b₄] ∧ p₄ ∈ line[ℝ, c₄, d₄]) →
  ∃ T : Finset (W × W × W), ExplicitDisjoint T ∧ ρ * (W.card : ℝ)^2 ≤ T.card ∧
    (T : Set (W × W × W)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
    (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ A) ∧
    ∃ u : ℝ² → ℝˣ, ∃ t : (W × W × W) → ℝ,
      (∀ e ∈ T, (e.2.2 : ℝ²) = (1 - t e) • (e.1 : ℝ²) + (t e) • (e.2.1 : ℝ²) ∧
        (u (e.2.2 : ℝ²) : ℝ) = (1 - t e) * (u (e.1 : ℝ²) : ℝ) + (t e) * (u (e.2.1 : ℝ²) : ℝ)) ∧
      (∀ e₁ ∈ T, ∀ e₂ ∈ T, e₁.1 = e₂.1 →
        t e₁ * (u (e₁.2.1 : ℝ²) : ℝ) * (u (e₂.2.2 : ℝ²) : ℝ) = t e₂ * (u (e₂.2.1 : ℝ²) : ℝ) * (u (e₁.2.2 : ℝ²) : ℝ))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1.H2 := by
  intro h1 h2 h3 h4 C η hη
  obtain ⟨ρ, hρ, N, hN⟩ := h4 C η hη
  refine ⟨ρ, hρ, max N 1, fun W B hWN h5 hBW hBcard A hAcard hA => ?_⟩
  have hAne := h1 η hη W (le_trans (le_max_right N 1) hWN) A hAcard
  have hB16 : 16 ≤ B.card := h2 B A hAne fun L hL => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄, hsub, hc16, _⟩ := hA L hL
    exact ⟨{a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄}, hsub, hc16⟩
  exact hN W B (le_trans (le_max_left N 1) hWN) h5 hBW hBcard A hAcard hAne hB16 (h3 W h5 A (fun L hL => (hA L hL).1)) hA

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R2
