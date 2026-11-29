import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2

/-!
# Uniform lower and upper sum bounds and shift monotonicity (R2) for Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R2.H2

Credit: @DPS0340
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R2

open Real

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
    ∀ k : ℕ, 5 ≤ k → ∃ B c ε : ℝ, 0 < B ∧ 0 < c ∧ 0 < ε ∧
        ∀ p q : ℕ, p.Prime → ∀ g : ZMod p → ℕ, (∀ u : ZMod p, g u < q) →
          (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → g (a + (i : ZMod p) * d) = g a) →
          exp (c * log (p : ℝ) ^ ε) ≤ B * (q : ℝ)
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R2
