import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3

/-!
# Planar point-subset cardinality, set-difference split, and off-diagonal pair count (R1) for Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R3.H3

We reduce `Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R3.H3` into four hypotheses (`H1`, `H2`, `H3` proved; `H4` open):
- `H1`: Subset cardinality monotonicity `T ⊆ S → T.card ≤ S.card` on `Finset (EuclideanSpace ℝ (Fin 2))`.
- `H2`: Complement partition identity `(S \ B).card + B.card = S.card` for `B ⊆ S`.
- `H3`: Ordered distinct-pair count `S.offDiag.card = S.card * S.card - S.card`.
- `H4`: `Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R3.H3` equipped with `H1`, `H2`, and `H3`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3_H3_R1

open EuclideanGeometry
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
    (∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),
      (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
      (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card) →
      (∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
      ∀ (p₀ v : ℝ²) (t₀ : ℝ), MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
      ∀ R : Finset ℝ, (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d) →
      (
        ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
           ∀ V B : Finset ℝ², N ≤ V.card → Disjoint V B →
           NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) → B.card^2 ≤ K*V.card →
           ∀ (χ : ℝ² → Fin 4 × Fin 4) (U : Fin 4 → Finset ℝ²),
           (∀ i, U i ⊆ V) → (∀ i j, i ≠ j → Disjoint (U i) (U j)) →
           (∀ i, ∀ p ∈ U i, ∃ w : Fin 4 → ℝ²,
             (∀ j, w j ∈ B ∧ χ (w j) = (i,j)) ∧
             line[ℝ,w 0,w 1] ≠ line[ℝ,w 2,w 3] ∧ p ∈ line[ℝ,w 0,w 1] ∧ p ∈ line[ℝ,w 2,w 3]) →
           ∀ G : Finset (AffineSubspace ℝ ℝ²),
           (∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ ∀ i, ∃ p ∈ U i, p ∈ L) →
           (G.card : ℝ) < ε * (V.card : ℝ)^2
      )
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3.H3 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3_H3_R1
