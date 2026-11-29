import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R3_H2_R3

/-!
# Uniform lower and upper sum bounds and shift monotonicity (R2) for Erdos142.erdos_142.variants.lower.R3.H2.R2.H1.R3.H2.R3.H2

Credit: @DPS0340
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R3_H2_R3_H2_R2

open Filter Real Finset Erdos142
open scoped BigOperators

def H1 : Prop :=
  ∀ (A : Finset ℕ) (f : ℕ → ℝ) (c : ℝ), (∀ x ∈ A, c ≤ f x) → (A.card : ℝ) * c ≤ ∑ x ∈ A, f x

def H2 : Prop :=
  ∀ (A : Finset ℕ) (f : ℕ → ℝ) (M : ℝ), (∀ x ∈ A, f x ≤ M) → ∑ x ∈ A, f x ≤ (A.card : ℝ) * M

def H3 : Prop :=
  ∀ a b k : ℕ, a ≤ b → a + k ≤ b + k

def H4 : Prop :=
  (∀ (A : Finset ℕ) (f : ℕ → ℝ) (c : ℝ), (∀ x ∈ A, c ≤ f x) → (A.card : ℝ) * c ≤ ∑ x ∈ A, f x) →
  (∀ (A : Finset ℕ) (f : ℕ → ℝ) (M : ℝ), (∀ x ∈ A, f x ≤ M) → ∑ x ∈ A, f x ≤ (A.card : ℝ) * M) →
  (∀ a b k : ℕ, a ≤ b → a + k ≤ b + k) →
  (
    ∃ (c₁ : ℝ) (K₁ : ℕ), 0 < c₁ ∧
        ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (α : ℝ),
          (∀ x, |f x| ≤ 1) → 0 < α →
          ∀ ξ : ZMod p → ZMod p,
            (p : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤
              ∑ h : ZMod p,
                ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 →
            c₁ * α ^ K₁ * (p : ℝ) ^ 3 ≤
              ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
                (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
                  ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℕ) : ℝ)
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R3_H2_R3.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R3_H2_R3_H2_R2
