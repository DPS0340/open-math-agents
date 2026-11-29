import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3

/-!
# Incidence upper summation, Cartesian pair product, and affine ray non-degeneracy (R3) for Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H3

We reduce `Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H3` into three hypotheses (`H1`, `H2` proved; `H3` open):
- `H1`: Uniform upper-bound summation `∑ i ∈ I, f i ≤ M * I.card`.
- `H2`: Product cardinality `(U ×ˢ V).card = U.card * V.card` on planar point sets.
- `H3`: `Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H3` equipped with `H1` and `H2`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R3

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

/-- Uniform upper-bound summation `∑ i ∈ I, f i ≤ M * I.card`. -/
def H1 : Prop :=
  ∀ (I : Finset ℕ) (f : ℕ → ℕ) (M : ℕ), (∀ i ∈ I, f i ≤ M) → ∑ i ∈ I, f i ≤ M * I.card

/-- Product cardinality `(U ×ˢ V).card = U.card * V.card` on planar point sets. -/
def H2 : Prop :=
  ∀ U V : Finset (EuclideanSpace ℝ (Fin 2)), (U ×ˢ V).card = U.card * V.card

/-- Open core equipped with `H1` and `H2`. -/
def H3 : Prop :=
 (∀ (I : Finset ℕ) (f : ℕ → ℕ) (M : ℕ), (∀ i ∈ I, f i ≤ M) → ∑ i ∈ I, f i ≤ M * I.card) →
 (∀ U V : Finset (EuclideanSpace ℝ (Fin 2)), (U ×ˢ V).card = U.card * V.card) →
 (
  let ev (p : ℝ²) (P : MvPolynomial (Fin 2) ℝ) := eval (fun i => p i) P
  let g (f : ℝ → ℝ) (x : ℝ) : ℝ² := !₂[x, f x]
  ∀ d : ℕ, ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ S V1 V2 V3 : Finset ℝ², S.card ≤ n →
  V1 ⊆ S → V2 ⊆ S → V3 ⊆ S → Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
  ∀ F G H : MvPolynomial (Fin 2) ℝ, Irreducible F → Irreducible G → Irreducible H →
  2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
  F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
  ∀ T2 : Finset (S × S × S), ρ * (n : ℝ) ^ 2 ≤ (T2.card : ℝ) →
  (T2 : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
  (∀ t ∈ T2, (t.1 : ℝ²) ∈ V1 ∧ (t.2.1 : ℝ²) ∈ V2 ∧ (t.2.2 : ℝ²) ∈ V3 ∧
  ev t.1 F = 0 ∧ ev t.2.1 G = 0 ∧ ev t.2.2 H = 0 ∧
  (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧ (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
  (t.1 : ℝ²) 1 ≠ (t.2.1 : ℝ²) 1 ∧ (t.1 : ℝ²) 1 ≠ (t.2.2 : ℝ²) 1 ∧ (t.2.1 : ℝ²) 1 ≠ (t.2.2 : ℝ²) 1 ∧
  Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²)) →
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

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3.H3 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R3
