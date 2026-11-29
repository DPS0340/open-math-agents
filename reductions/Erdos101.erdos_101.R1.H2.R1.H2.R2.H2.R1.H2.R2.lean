import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

def H1 : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 2 ≤ F.totalDegree →
    F ≠ 0 ∧ 1 ≤ F.totalDegree

def H2 : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℝ, (pderiv 1 F).totalDegree ≤ F.totalDegree

def H3 : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℝ, (pderiv 0 F).totalDegree ≤ F.totalDegree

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
  F ≠ 0 → G ≠ 0 → (pderiv 0 F).totalDegree ≤ F.totalDegree → (pderiv 1 F).totalDegree ≤ F.totalDegree →
  (B.card : ℝ) ≤ η * (n : ℝ) ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4 d η hη
  obtain ⟨N, hN⟩ := h4 d η hη
  refine ⟨N, fun n hn S X Y Z hSn h5 hXS hYS hZS hXc hYc hZc F G H hFi hGi hHi hFG hFH hGH hF2 hG2 hH2 hFd hGd hHd hFX hGY hHZ B hB hBX hBY hBZ => ?_⟩
  exact hN n hn S X Y Z hSn h5 hXS hYS hZS hXc hYc hZc F G H hFi hGi hHi hFG hFH hGH hF2 hG2 hH2 hFd hGd hHd hFX hGY hHZ B hB hBX hBY hBZ
    (h1 F hFi hF2).1 (h1 G hGi hG2).1 (h3 F) (h2 F)

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1_H2_R2
