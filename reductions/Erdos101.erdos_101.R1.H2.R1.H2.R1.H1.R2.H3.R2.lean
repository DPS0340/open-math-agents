import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2

/-!
# Disjoint point-set union, incidence lower sum, and Cauchy-Schwarz bound (R2) for Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R2.H3

We reduce `Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R2.H3` into three hypotheses (`H1`, `H2` proved; `H3` open):
- `H1`: Disjoint planar union additivity `(A ∪ B).card = A.card + B.card`.
- `H2`: Uniform lower-bound summation `k * I.card ≤ ∑ i ∈ I, f i`.
- `H3`: `Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R2.H3` equipped with `H1` and `H2`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2_H3_R2

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

/-- Disjoint planar union additivity `(A ∪ B).card = A.card + B.card`. -/
def H1 : Prop :=
  ∀ A B : Finset (EuclideanSpace ℝ (Fin 2)), Disjoint A B → (A ∪ B).card = A.card + B.card

/-- Uniform lower-bound summation `k * I.card ≤ ∑ i ∈ I, f i`. -/
def H2 : Prop :=
  ∀ (I : Finset ℕ) (f : ℕ → ℕ) (k : ℕ), (∀ i ∈ I, k ≤ f i) → k * I.card ≤ ∑ i ∈ I, f i

/-- Open core equipped with `H1` and `H2`. -/
def H3 : Prop :=
 (∀ A B : Finset (EuclideanSpace ℝ (Fin 2)), Disjoint A B → (A ∪ B).card = A.card + B.card) →
 (∀ (I : Finset ℕ) (f : ℕ → ℕ) (k : ℕ), (∀ i ∈ I, k ≤ f i) → k * I.card ≤ ∑ i ∈ I, f i) →
 (
  let ev (p : ℝ²) (P : MvPolynomial (Fin 2) ℝ) := eval (fun i => p i) P
  let g (f : ℝ → ℝ) (x : ℝ) : ℝ² := !₂[x, f x]
  ∀ d : ℕ, ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ S : Finset ℝ², S.card ≤ n →
  ∀ F G H : MvPolynomial (Fin 2) ℝ, Irreducible F → Irreducible G → Irreducible H →
  2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
  F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
  ∀ T2 : Finset (S × S × S), ρ * (n : ℝ) ^ 2 ≤ (T2.card : ℝ) →
  (T2 : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
  (∀ t ∈ T2, ev t.1 F = 0 ∧ ev t.2.1 G = 0 ∧ ev t.2.2 H = 0 ∧
  ev t.1 (pderiv 1 F) ≠ 0 ∧ ev t.2.1 (pderiv 1 G) ≠ 0 ∧ ev t.2.2 (pderiv 1 H) ≠ 0 ∧
  (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧ (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
  Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²) ∧
  (ρ / 3) * n ≤ (T2.filter (·.1 = t.1)).card ∧ (ρ / 3) * n ≤ (T2.filter (·.2.1 = t.2.1)).card ∧
  (ρ / 3) * n ≤ (T2.filter (·.2.2 = t.2.2)).card) →
  ∃ (e : ℝ² ≃ᵃ[ℝ] ℝ²) (r : ℝ) (α β γ f₁ f₂ f₃ : ℝ → ℝ), 0 < r ∧ let I := Set.Ioo (-r) r
  let C := fun h => ContinuousOn h I
  C α ∧ C β ∧ C γ ∧ C f₁ ∧ C f₂ ∧ C f₃ ∧ Set.InjOn f₁ I ∧ Set.InjOn f₂ I ∧ Set.InjOn f₃ I ∧
  (∀ x ∈ I, α x < β x ∧ β x < γ x) ∧
  (∀ x ∈ I, ev (e.symm (g α x)) F = 0 ∧ ev (e.symm (g β x)) G = 0 ∧ ev (e.symm (g γ x)) H = 0) ∧
  (∀ L : AffineSubspace ℝ ℝ², ∀ p₁ p₂ q : ℝ², p₁ ≠ p₂ → p₁ ∈ L → p₂ ∈ L → q ∈ L →
  ∀ x₁ ∈ I, ∀ x₂ ∈ I, ∀ y ∈ I,
  ¬ ((p₁ = g α x₁ ∧ p₂ = g α x₂ ∧ (q = g β y ∨ q = g γ y)) ∨
  (p₁ = g β x₁ ∧ p₂ = g β x₂ ∧ (q = g α y ∨ q = g γ y)) ∨
  (p₁ = g γ x₁ ∧ p₂ = g γ x₂ ∧ (q = g α y ∨ q = g β y)))) ∧
  (∀ x₁ ∈ I, ∀ x₂ ∈ I, ∀ x₃ ∈ I,
  Collinear ℝ ({g α x₁, g β x₂, g γ x₃} : Set ℝ²) ↔ f₁ x₁ + f₂ x₂ + f₃ x₃ = 0)
 )

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2.H3 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2_H3_R2
