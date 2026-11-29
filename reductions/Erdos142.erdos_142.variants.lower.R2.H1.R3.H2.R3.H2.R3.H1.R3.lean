import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R3

/-!
# Monotone nonnegative subset sums, interval cardinality, and progression strict order (R3) for Erdos142.erdos_142.variants.lower.R2.H1.R3.H2.R3.H2.R3.H1

Credit: @DPS0340
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R3_H1_R3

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
    ∀ (p : ℕ) [Fact p.Prime] (E : Finset (ZMod p)),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod p) * d ∈ E) →
        let α : ℝ := (E.card : ℝ) / (p : ℝ)
        let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
        let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
        let g2 : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
        let g3 : ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
        let g4 : ZMod p → ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
        2 ≤ α ^ 5 * (p : ℝ) →
        (p : ℝ) ^ 6 * (α ^ 6 / 12) ^ 32 ≤
          ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
            g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅)
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R3.H1 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R3_H1_R3
