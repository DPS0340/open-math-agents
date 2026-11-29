import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R3_H2_R2

/-!
# Monotone nonnegative subset sums, interval cardinality, and progression strict order (R3) for Erdos142.erdos_142.variants.lower.R3.H2.R3.H2.R3.H2.R2.H2

Credit: @DPS0340
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R3_H2_R2_H2_R3

open Filter Real Finset Erdos142
open scoped BigOperators

def H1 : Prop :=
  ∀ (A B : Finset ℕ) (f : ℕ → ℝ), A ⊆ B → (∀ x ∈ B, 0 ≤ f x) → ∑ x ∈ A, f x ≤ ∑ x ∈ B, f x

def H2 : Prop :=
  ∀ n : ℕ, (Finset.Icc 1 n).card = n

def H3 : Prop :=
  ∀ a d : ℕ, 0 < d → a < a + d ∧ a + d < a + 2 * d

def H4 : Prop :=
  (∀ (A B : Finset ℕ) (f : ℕ → ℝ), A ⊆ B → (∀ x ∈ B, 0 ≤ f x) → ∑ x ∈ A, f x ≤ ∑ x ∈ B, f x) →
  (∀ n : ℕ, (Finset.Icc 1 n).card = n) →
  (∀ a d : ℕ, 0 < d → a < a + d ∧ a + d < a + 2 * d) →
  (
    ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ), (∀ x, |f x| ≤ 1) →
        ∃ ξ : ZMod p → ZMod p → ZMod p,
          ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
            (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
            (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
            ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
            (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) ≤
          (p : ℝ) * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
            ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R3_H2_R2.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R3_H2_R2_H2_R3
