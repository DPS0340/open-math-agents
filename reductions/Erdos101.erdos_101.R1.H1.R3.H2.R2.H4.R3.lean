import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2

/-!
# Focal pencil union pinching and density cap `3 * η ≤ 1` for Erdos101.erdos_101.R1.H1.R3.H2.R2.H4

We reduce `Erdos101.erdos_101.R1.H1.R3.H2.R2.H4` into two steps:
- `H1`: `3 * η * S.card ≤ (P1 ∪ P2 ∪ P3).card`, `(P1 ∪ P2 ∪ P3).card ≤ S.card - 1`, and `3 * η ≤ 1`.
- `H2`: bounded-degree curve capture carrying focal union pinching and `3 * η ≤ 1`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Disjoint focal pencil union bounds `3 * η * |S| ≤ |P1 ∪ P2 ∪ P3| ≤ |S| - 1` and `3 * η ≤ 1`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ S : Finset ℝ², 1 ≤ S.card →
    ∀ P1 P2 P3 : Finset (AffineSubspace ℝ ℝ²),
      Disjoint P1 P2 → Disjoint P2 P3 → Disjoint P3 P1 →
      η * S.card ≤ P1.card → η * S.card ≤ P2.card → η * S.card ≤ P3.card →
      3 * P1.card ≤ S.card - 1 → 3 * P2.card ≤ S.card - 1 → 3 * P3.card ≤ S.card - 1 →
      3 * η * (S.card : ℝ) ≤ ((P1 ∪ P2 ∪ P3).card : ℝ) ∧
      (P1 ∪ P2 ∪ P3).card ≤ S.card - 1 ∧ 3 * η ≤ 1

/-- Bounded-degree curve capture carrying focal pencil union pinching and `3 * η ≤ 1`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W : Finset ℝ², N ≤ S.card → W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W.card →
      ∀ q1 q2 q3 : ℝ², q1 ∈ S → q2 ∈ S → q3 ∈ S → ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
        (∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
          line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        let P1 := W.image (fun p => line[ℝ, q1, p])
        let P2 := W.image (fun p => line[ℝ, q2, p])
        let P3 := W.image (fun p => line[ℝ, q3, p])
        Disjoint P1 P2 → Disjoint P2 P3 → Disjoint P3 P1 →
        η * S.card ≤ P1.card → η * S.card ≤ P2.card → η * S.card ≤ P3.card →
        3 * P1.card ≤ S.card - 1 → 3 * P2.card ≤ S.card - 1 → 3 * P3.card ≤ S.card - 1 →
        W.card ≤ P1.card * P2.card → W.card ≤ P2.card * P3.card → W.card ≤ P3.card * P1.card →
        ∀ A0 : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A0, q1 ∉ L ∧ q2 ∉ L ∧ q3 ∉ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
          (η * (S.card : ℝ) - 3) * (W.card : ℝ) ≤ 4 * (A0.card : ℝ) →
        ∀ t : ℝ, (∀ p ∈ S, ∀ q ∈ S, p 0 + t * p 1 = q 0 + t * q 1 → p = q) →
        3 * η * (S.card : ℝ) ≤ ((P1 ∪ P2 ∪ P3).card : ℝ) →
        (P1 ∪ P2 ∪ P3).card ≤ S.card - 1 → 3 * η ≤ 1 →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2.H4 := by
  intro h1 h2 η hη
  obtain ⟨d, c, hc, N, hN⟩ := h2 η hη
  refine ⟨d, c, hc, max 1 N, ?_⟩
  intro S W hS hWS hncS hW q1 q2 q3 hq1 hq2 hq3 hnc hweb hstars
  dsimp only
  intro hd12 hd23 hd31 hP1 hP2 hP3 hu1 hu2 hu3 hp12 hp23 hp31 A0 hA0 hA0c t ht
  obtain ⟨hu_lo, hu_hi, h3η⟩ :=
    h1 η hη S (by omega) _ _ _ hd12 hd23 hd31 hP1 hP2 hP3 hu1 hu2 hu3
  exact hN S W ((le_max_right ..).trans hS) hWS hncS hW q1 q2 q3 hq1 hq2 hq3 hnc hweb hstars
    hd12 hd23 hd31 hP1 hP2 hP3 hu1 hu2 hu3 hp12 hp23 hp31 A0 hA0 hA0c t ht hu_lo hu_hi h3η

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R3
