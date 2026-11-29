import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R3

/-!
# General-position horizontal shear projection for Erdos101.erdos_101.R1.H1.R3.H2.R3.H4

We reduce `Erdos101.erdos_101.R1.H1.R3.H2.R3.H4` into two steps:
- `H1`: existence of a horizontal shear `p ↦ p 0 + t * p 1` strictly injective on `S`.
- `H2`: bounded-degree curve capture carrying an injective shear coordinate `t`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Existence of a horizontal shear `p ↦ p 0 + t * p 1` injective on any finite `S ⊆ ℝ²`. -/
def H1 : Prop :=
  ∀ S : Finset ℝ², ∃ t : ℝ, ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 + t * p 1 ≠ q 0 + t * q 1

/-- Bounded-degree curve capture on a regularized four-web equipped with an injective shear `t`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W4 : Finset ℝ², N ≤ S.card → W4 ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W4.card →
      ∀ q1 q2 q3 q4 : ℝ², q1 ∈ S → q2 ∈ S → q3 ∈ S → q4 ∈ S →
        ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
        q4 ≠ q1 → q4 ≠ q2 → q4 ≠ q3 → q4 ∉ W4 →
        (∀ p ∈ W4, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
          line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q4, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        (∀ p ∈ W4, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        let P4 := W4.image (fun p => line[ℝ, q4, p])
        (∀ L ∈ P4, (W4.filter (fun p => line[ℝ, q4, p] = L)).card ≤ 3) →
        W4.card ≤ 3 * P4.card → 3 * P4.card ≤ S.card - 1 →
        ∀ t : ℝ, (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 + t * p 1 ≠ q 0 + t * q 1) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W4.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3.H4 := by
  intro h1 h2 η hη
  obtain ⟨d, c, hc, N, hN⟩ := h2 η hη
  refine ⟨d, c, hc, N, ?_⟩
  intro S W4 hS hWS hncS hW4 q1 q2 q3 q4 hq1 hq2 hq3 hq4 hnc h41 h42 h43 hq4W hweb hstars
  dsimp only
  intro hcap4 hlow4 hup4
  obtain ⟨t, ht⟩ := h1 S
  exact hN S W4 hS hWS hncS hW4 q1 q2 q3 q4 hq1 hq2 hq3 hq4 hnc h41 h42 h43 hq4W hweb hstars
    hcap4 hlow4 hup4 t ht

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R1
