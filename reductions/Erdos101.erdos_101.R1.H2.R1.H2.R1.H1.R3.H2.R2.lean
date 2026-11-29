import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3

/-!
# Disjoint point-set union, incidence lower sum, and Cauchy-Schwarz bound (R2) for Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H2

We reduce `Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H2` into four hypotheses (`H1`, `H2`, `H3` proved; `H4` open):
- `H1`: Disjoint planar union additivity `(A ∪ B).card = A.card + B.card`.
- `H2`: Uniform lower-bound summation `k * I.card ≤ ∑ i ∈ I, f i`.
- `H3`: Finite Cauchy-Schwarz inequality `(∑ i ∈ I, f i) ^ 2 ≤ I.card * ∑ i ∈ I, (f i) ^ 2`.
- `H4`: `Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H2` equipped with `H1`, `H2`, and `H3`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H2_R2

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
    ∀ S : Finset ℝ², ∀ T : Finset (S × S × S),
        (T : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
        (∀ t ∈ T, (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
          (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
          Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²)) →
        (T.filter (fun t => (t.1 : ℝ²) 1 = (t.2.1 : ℝ²) 1 ∨
          (t.1 : ℝ²) 1 = (t.2.2 : ℝ²) 1 ∨ (t.2.1 : ℝ²) 1 = (t.2.2 : ℝ²) 1)).card ≤ S.card
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H2_R2
