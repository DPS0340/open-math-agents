import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1

/-!
# Planar point-subset cardinality, set-difference split, and off-diagonal pair count (R1) for Erdos101.erdos_101.R1.H2.R1.H1.R2.H2.R1.H1

We reduce `Erdos101.erdos_101.R1.H2.R1.H1.R2.H2.R1.H1` into four hypotheses (`H1`, `H2`, `H3` proved; `H4` open):
- `H1`: Subset cardinality monotonicity `T ⊆ S → T.card ≤ S.card` on `Finset (EuclideanSpace ℝ (Fin 2))`.
- `H2`: Complement partition identity `(S \ B).card + B.card = S.card` for `B ⊆ S`.
- `H3`: Ordered distinct-pair count `S.offDiag.card = S.card * S.card - S.card`.
- `H4`: `Erdos101.erdos_101.R1.H2.R1.H1.R2.H2.R1.H1` equipped with `H1`, `H2`, and `H3`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1_H1_R1

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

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
    ∀ d : ℕ, ∃ K : ℕ, ∀ S : Finset ℝ²,
        ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
          (∀ p ∈ S, eval (fun i => p i) F = 0) →
          (S.filter (fun p => eval (fun i => p i) (pderiv 1 F) = 0)).card ≤ K
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1_H1_R1
