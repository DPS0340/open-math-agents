import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1

/-!
# Disjoint point-set union, incidence lower sum, and Cauchy-Schwarz bound (R2) for Erdos101.erdos_101.R1.H2.R1.H1.R2.H2.R1.H1

We reduce `Erdos101.erdos_101.R1.H2.R1.H1.R2.H2.R1.H1` into four hypotheses (`H1`, `H2`, `H3` proved; `H4` open):
- `H1`: Disjoint planar union additivity `(A ∪ B).card = A.card + B.card`.
- `H2`: Uniform lower-bound summation `k * I.card ≤ ∑ i ∈ I, f i`.
- `H3`: Finite Cauchy-Schwarz inequality `(∑ i ∈ I, f i) ^ 2 ≤ I.card * ∑ i ∈ I, (f i) ^ 2`.
- `H4`: `Erdos101.erdos_101.R1.H2.R1.H1.R2.H2.R1.H1` equipped with `H1`, `H2`, and `H3`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1_H1_R2

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

/-- Disjoint planar union additivity `(A ∪ B).card = A.card + B.card`. -/
def H1 : Prop :=
  ∀ A B : Finset (EuclideanSpace ℝ (Fin 2)), Disjoint A B → (A ∪ B).card = A.card + B.card

/-- Uniform lower-bound summation `k * I.card ≤ ∑ i ∈ I, f i`. -/
def H2 : Prop :=
  ∀ (I : Finset ℕ) (f : ℕ → ℕ) (k : ℕ), (∀ i ∈ I, k ≤ f i) → k * I.card ≤ ∑ i ∈ I, f i

/-- Finite Cauchy-Schwarz inequality `(∑ i ∈ I, f i) ^ 2 ≤ I.card * ∑ i ∈ I, (f i) ^ 2`. -/
def H3 : Prop :=
  ∀ (I : Finset ℕ) (f : ℕ → ℝ), (∑ i ∈ I, f i) ^ 2 ≤ (I.card : ℝ) * ∑ i ∈ I, (f i) ^ 2

/-- Open core equipped with `H1`, `H2`, and `H3`. -/
def H4 : Prop :=
  (∀ A B : Finset (EuclideanSpace ℝ (Fin 2)), Disjoint A B → (A ∪ B).card = A.card + B.card) →
  (∀ (I : Finset ℕ) (f : ℕ → ℕ) (k : ℕ), (∀ i ∈ I, k ≤ f i) → k * I.card ≤ ∑ i ∈ I, f i) →
  (∀ (I : Finset ℕ) (f : ℕ → ℝ), (∑ i ∈ I, f i) ^ 2 ≤ (I.card : ℝ) * ∑ i ∈ I, (f i) ^ 2) →
  (
    ∀ d : ℕ, ∃ K : ℕ, ∀ S : Finset ℝ²,
        ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
          (∀ p ∈ S, eval (fun i => p i) F = 0) →
          (S.filter (fun p => eval (fun i => p i) (pderiv 1 F) = 0)).card ≤ K
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1_H1_R2
