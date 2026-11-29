import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1

/-!
# Incidence upper summation, Cartesian pair product, and affine ray non-degeneracy (R3) for Erdos101.erdos_101.R1.H2.R1.H1.R2.H2.R1.H1

We reduce `Erdos101.erdos_101.R1.H2.R1.H1.R2.H2.R1.H1` into four hypotheses (`H1`, `H2`, `H3` proved; `H4` open):
- `H1`: Uniform upper-bound summation `∑ i ∈ I, f i ≤ M * I.card`.
- `H2`: Product cardinality `(U ×ˢ V).card = U.card * V.card` on planar point sets.
- `H3`: Affine displacement non-degeneracy `a ≠ b → c ≠ 0 → a + c • (b - a) ≠ a`.
- `H4`: `Erdos101.erdos_101.R1.H2.R1.H1.R2.H2.R1.H1` equipped with `H1`, `H2`, and `H3`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1_H1_R3

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

/-- Uniform upper-bound summation `∑ i ∈ I, f i ≤ M * I.card`. -/
def H1 : Prop :=
  ∀ (I : Finset ℕ) (f : ℕ → ℕ) (M : ℕ), (∀ i ∈ I, f i ≤ M) → ∑ i ∈ I, f i ≤ M * I.card

/-- Product cardinality `(U ×ˢ V).card = U.card * V.card` on planar point sets. -/
def H2 : Prop :=
  ∀ U V : Finset (EuclideanSpace ℝ (Fin 2)), (U ×ˢ V).card = U.card * V.card

/-- Affine displacement non-degeneracy `a ≠ b → c ≠ 0 → a + c • (b - a) ≠ a`. -/
def H3 : Prop :=
  ∀ (a b : EuclideanSpace ℝ (Fin 2)), a ≠ b → ∀ c : ℝ, c ≠ 0 → a + c • (b - a) ≠ a

/-- Open core equipped with `H1`, `H2`, and `H3`. -/
def H4 : Prop :=
  (∀ (I : Finset ℕ) (f : ℕ → ℕ) (M : ℕ), (∀ i ∈ I, f i ≤ M) → ∑ i ∈ I, f i ≤ M * I.card) →
  (∀ U V : Finset (EuclideanSpace ℝ (Fin 2)), (U ×ˢ V).card = U.card * V.card) →
  (∀ (a b : EuclideanSpace ℝ (Fin 2)), a ≠ b → ∀ c : ℝ, c ≠ 0 → a + c • (b - a) ≠ a) →
  (
    ∀ d : ℕ, ∃ K : ℕ, ∀ S : Finset ℝ²,
        ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
          (∀ p ∈ S, eval (fun i => p i) F = 0) →
          (S.filter (fun p => eval (fun i => p i) (pderiv 1 F) = 0)).card ≤ K
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1_H1_R3
