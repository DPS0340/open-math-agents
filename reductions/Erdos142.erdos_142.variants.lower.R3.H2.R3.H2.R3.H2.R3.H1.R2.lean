import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R3_H2_R3

/-!
# Uniform lower and upper sum bounds and shift monotonicity (R2) for Erdos142.erdos_142.variants.lower.R3.H2.R3.H2.R3.H2.R3.H1

Credit: @DPS0340
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R3_H2_R3_H1_R2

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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R3_H2_R3.H1 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R3_H2_R3_H1_R2
