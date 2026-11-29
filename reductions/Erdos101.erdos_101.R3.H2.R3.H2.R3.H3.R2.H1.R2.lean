import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2

/-!
# Disjoint point-set union, incidence lower sum, and Cauchy-Schwarz bound (R2) for Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R2.H1

We reduce `Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R2.H1` into four hypotheses (`H1`, `H2`, `H3` proved; `H4` open):
- `H1`: Disjoint planar union additivity `(A ∪ B).card = A.card + B.card`.
- `H2`: Uniform lower-bound summation `k * I.card ≤ ∑ i ∈ I, f i`.
- `H3`: Finite Cauchy-Schwarz inequality `(∑ i ∈ I, f i) ^ 2 ≤ I.card * ∑ i ∈ I, (f i) ^ 2`.
- `H4`: `Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R2.H1` equipped with `H1`, `H2`, and `H3`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R2

open EuclideanGeometry Finset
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
    ∀ c C : ℕ, 6 ≤ c →
        ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
          NonCollinearFor 5 (T : Set ℝ²) →
          B ⊆ T → B.card ^ 2 ≤ C * T.card →
          K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
          ∀ W : ℝ² → Finset ℝ²,
            (∀ p ∈ T \ B, (W p).card = 4 ∧ ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
              W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
              line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
            let Δ := ((T \ B).powersetCard 3).filter (fun s : Finset ℝ² =>
              ¬ Collinear ℝ (s : Set ℝ²) ∧
              ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
                line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
                (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
                (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
                  p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))
            ∀ v ∈ T \ B, 3 * T.card ^ 2 ≤ c * (Δ.filter (fun s => v ∈ s)).card →
            2 * ((T \ B).filter (fun p => p ≠ v ∧
              line[ℝ, v, p] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card ≤ T.card →
            c ^ 2 * ∑ u ∈ T \ B, (Δ.filter (fun s => u ∈ s)).card ^ 2 < 9 * T.card ^ 5
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2.H1 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R2
