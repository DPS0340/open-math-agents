import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2

/-!
# Planar point-subset cardinality, set-difference split, and off-diagonal pair count (R1) for Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R2.H3

We reduce `Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R2.H3` into four hypotheses (`H1`, `H2`, `H3` proved; `H4` open):
- `H1`: Subset cardinality monotonicity `T ⊆ S → T.card ≤ S.card` on `Finset (EuclideanSpace ℝ (Fin 2))`.
- `H2`: Complement partition identity `(S \ B).card + B.card = S.card` for `B ⊆ S`.
- `H3`: Ordered distinct-pair count `S.offDiag.card = S.card * S.card - S.card`.
- `H4`: `Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R2.H3` equipped with `H1`, `H2`, and `H3`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2_H3_R1

open EuclideanGeometry SimpleGraph
open scoped Classical
open Erdos101
open Finset
open MvPolynomial
open scoped BigOperators

/-- Subset cardinality monotonicity `T ⊆ S → T.card ≤ S.card` on `Finset (EuclideanSpace ℝ (Fin 2))`. -/
def H1 : Prop :=
  ∀ S T : Finset (EuclideanSpace ℝ (Fin 2)), T ⊆ S → T.card ≤ S.card

/-- Complement partition identity `(S \ B).card + B.card = S.card` for `B ⊆ S`. -/
def H2 : Prop :=
  ∀ S B : Finset (EuclideanSpace ℝ (Fin 2)), B ⊆ S → (S \ B).card + B.card = S.card

/-- Ordered distinct-pair count `S.offDiag.card = S.card * S.card - S.card`. -/
def H3 : Prop :=
  ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), S.offDiag.card = S.card * S.card - S.card

/-- Open core equipped with `H1`, `H2`, and `H3`. -/
def H4 : Prop :=
  (∀ S T : Finset (EuclideanSpace ℝ (Fin 2)), T ⊆ S → T.card ≤ S.card) →
  (∀ S B : Finset (EuclideanSpace ℝ (Fin 2)), B ⊆ S → (S \ B).card + B.card = S.card) →
  (∀ S : Finset (EuclideanSpace ℝ (Fin 2)), S.offDiag.card = S.card * S.card - S.card) →
  (
    (∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * A.card ≤ S.card * S.card - S.card) →
      (∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧
      (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1)) →
      (
        ∀ s C : ℕ, 0 < s → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
          NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
          (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
              a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
              p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
          (∀ G ⊆ B,
            let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
              a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
              p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d])
            (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
            3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
            ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ,a,b] = L) →
            T.card ^ 2 ≤ s * U.card ^ 2) →
          ∃ (G : SimpleGraph T) (D : Finset (Finset T)),
            (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²), ∃ A ∈ D,
              A ∈ G.cliqueFinset 3 ∧ ∀ p ∈ A, (p : ℝ²) ∈ L) ∧
            D.card ≤ (linesWithPointsFor 4 (T : Set ℝ²)).ncard ∧
            (((G.cliqueFinset 3 \ D).card : ℝ) < η * (T.card : ℝ)^3)
      )
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2.H3 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2_H3_R1
