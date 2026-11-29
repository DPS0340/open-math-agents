import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1_H2_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

def H1 : Prop :=
  ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
    ∀ L ∈ A, Set.InjOn (fun p : ℝ² => p 0) ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²)

def H2 : Prop :=
  ∀ B : Finset ℝ², ∀ A' : Finset (AffineSubspace ℝ ℝ²), A'.Nonempty →
    (∀ L ∈ A', ∃ S12 : Finset ℝ², S12 ⊆ B ∧ S12.card = 12) →
    12 ≤ B.card

def H3 : Prop :=
  ∀ W : Finset ℝ², ∀ L : AffineSubspace ℝ ℝ²,
    (∀ p ∈ W, ∀ q ∈ W, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
    ∀ p₁ ∈ W, ∀ p₂ ∈ W, ∀ p₃ ∈ W,
      p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → L = line[ℝ, p₁, p₂] → p₃ ∈ L →
      ∃ t : ℝ, t ≠ 0 ∧ t ≠ 1 ∧ p₃ = (1 - t) • p₁ + t • p₂

def H4 : Prop :=
  ∀ C : ℕ, ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ W B : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
  B ⊆ W → (B.card : ℝ) ^ 2 ≤ (C : ℝ) * W.card →
  ∀ A' : Finset (AffineSubspace ℝ ℝ²), η * (W.card : ℝ) ^ 2 ≤ A'.card →
  (∀ L ∈ A', (∀ q ∈ B, q ∉ L) ∧
    (∀ p ∈ W, ∀ q ∈ W, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) ∧
    ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L ∧
      ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ℝ²,
        ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²) ⊆ B ∧
        ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²).card = 12 ∧
        line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ p₁ ∈ line[ℝ, a₁, b₁] ∧ p₁ ∈ line[ℝ, c₁, d₁] ∧
        line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ p₂ ∈ line[ℝ, a₂, b₂] ∧ p₂ ∈ line[ℝ, c₂, d₂] ∧
        line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ p₃ ∈ line[ℝ, a₃, b₃] ∧ p₃ ∈ line[ℝ, c₃, d₃]) →
  (∀ L ∈ A', Set.InjOn (fun p : ℝ² => p 0) ((W.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²)) →
  12 ≤ B.card →
  (∀ L ∈ A', ∀ p₁ ∈ W, ∀ p₂ ∈ W, ∀ p₃ ∈ W, p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
    L = line[ℝ, p₁, p₂] → p₃ ∈ L → ∃ t : ℝ, t ≠ 0 ∧ t ≠ 1 ∧ p₃ = (1 - t) • p₁ + t • p₂) →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
    c * (W.card : ℝ) ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1.H2 := by
  intro h1 h2 h3 h4 C η hη
  obtain ⟨d, c, hc, N, hN⟩ := h4 C η hη
  refine ⟨d, c, hc, max N 1, fun W B hWN h5 hBW hB A' hAcard hA => ?_⟩
  have hWpos : (0 : ℝ) < W.card := Nat.cast_pos.mpr (by have := le_trans (le_max_right N 1) hWN; omega)
  have hAne : A'.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hAcard))
  have hB12 : 12 ≤ B.card := h2 B A' hAne fun L hL => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, hsub, hc12, _⟩ := hA L hL
    exact ⟨{a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃}, hsub, hc12⟩
  exact hN W B (le_trans (le_max_left N 1) hWN) h5 hBW hB A' hAcard hA
    (h1 W A' (fun L hL => (hA L hL).2.1)) hB12 (fun L hL => h3 W L (hA L hL).2.1)

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1_H2_R3
