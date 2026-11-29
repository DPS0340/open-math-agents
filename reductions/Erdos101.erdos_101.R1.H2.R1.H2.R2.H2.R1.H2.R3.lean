import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1_H2_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

def H1 : Prop :=
  ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
    ∀ L ∈ A, Set.InjOn (fun p : ℝ² => p 0) ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²)

def H2 : Prop :=
  ∀ S X Y Z : Finset ℝ², X ⊆ S → Y ⊆ S → Z ⊆ S →
    X.card ≤ S.card ∧ Y.card ≤ S.card ∧ Z.card ≤ S.card

def H3 : Prop :=
  ∀ S X Y : Finset ℝ², X ⊆ S → Y ⊆ S →
    ∀ B : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ B, (∃ x ∈ X, ∃ y ∈ Y, x ≠ y ∧ line[ℝ, x, y] = L) ∧
        ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
      ∀ L ∈ B, ∃ m b : ℝ, ∀ p ∈ S, p ∈ L → p 1 = m * p 0 + b

def H4 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ S X Y Z : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
  X ⊆ S → Y ⊆ S → Z ⊆ S →
  η * (n : ℝ) ≤ X.card → η * (n : ℝ) ≤ Y.card → η * (n : ℝ) ≤ Z.card →
  ∀ F G H : MvPolynomial (Fin 2) ℝ,
  Irreducible F → Irreducible G → Irreducible H →
  ¬ Associated F G → ¬ Associated F H → ¬ Associated G H →
  2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
  F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
  (∀ p ∈ X, eval (fun i => p i) F = 0) → (∀ p ∈ Y, eval (fun i => p i) G = 0) →
  (∀ p ∈ Z, eval (fun i => p i) H = 0) →
  ∀ B : Finset (AffineSubspace ℝ ℝ²),
  (∀ L ∈ B, (∃ x ∈ X, ∃ y ∈ Y, ∃ z ∈ Z, x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ line[ℝ, x, y] = L ∧ z ∈ L) ∧
    ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
  (∀ p ∈ X, η * (n : ℝ) ≤ (B.filter (fun L => p ∈ L)).card) →
  (∀ p ∈ Y, η * (n : ℝ) ≤ (B.filter (fun L => p ∈ L)).card) →
  (∀ p ∈ Z, η * (n : ℝ) ≤ (B.filter (fun L => p ∈ L)).card) →
  X.card ≤ S.card ∧ Y.card ≤ S.card ∧ Z.card ≤ S.card →
  (∀ L ∈ B, Set.InjOn (fun p : ℝ² => p 0) ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²)) →
  (∀ L ∈ B, ∃ m b : ℝ, ∀ p ∈ S, p ∈ L → p 1 = m * p 0 + b) →
  (B.card : ℝ) ≤ η * (n : ℝ) ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4 d η hη
  obtain ⟨N, hN⟩ := h4 d η hη
  refine ⟨N, fun n hn S X Y Z hSn h5 hXS hYS hZS hXc hYc hZc F G H hFi hGi hHi hFG hFH hGH hF2 hG2 hH2 hFd hGd hHd hFX hGY hHZ B hB hBX hBY hBZ => ?_⟩
  have hB2 : ∀ L ∈ B, (∃ x ∈ X, ∃ y ∈ Y, x ≠ y ∧ line[ℝ, x, y] = L) ∧
      ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 := fun L hL => by
    obtain ⟨⟨x, hx, y, hy, z, _, hxy, _, _, hLeq, _⟩, hnv⟩ := hB L hL
    exact ⟨⟨x, hx, y, hy, hxy, hLeq⟩, hnv⟩
  exact hN n hn S X Y Z hSn h5 hXS hYS hZS hXc hYc hZc F G H hFi hGi hHi hFG hFH hGH hF2 hG2 hH2 hFd hGd hHd hFX hGY hHZ B hB hBX hBY hBZ
    (h2 S X Y Z hXS hYS hZS) (h1 S B (fun L hL => (hB L hL).2)) (h3 S X Y hXS hYS B hB2)

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1_H2_R3
