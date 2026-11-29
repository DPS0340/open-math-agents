import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R1

/-!
# Monotone nonnegative subset sums, interval cardinality, and progression strict order (R3) for Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R2.H1.R1.H1

Credit: @DPS0340
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R1_H1_R3

open Filter Real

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
    ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (η : ℝ) (ξ : ZMod p → ZMod p),
        (∀ x, |f x| ≤ 1) → 0 ≤ η →
        (p : ℝ) ^ 3 * η ≤
          ∑ h : ZMod p,
            ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 →
        (p : ℝ) ^ 3 * η ^ 4 ≤
          (((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
            (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
              ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℝ)
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R1.H1 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R1_H1_R3
