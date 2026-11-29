import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3_H2_R1

/-!
# Uniform lower and upper sum bounds and shift monotonicity (R2) for Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R3.H2.R1.H1

Credit: @DPS0340
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3_H2_R1_H1_R2

open Erdos142 Filter Real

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
    ∀ k m : ℕ, 2 ≤ k → 0 < m → ∀ E : Finset (ZMod m),
        (¬ ∃ a d : ZMod m, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod m) * d ∈ E) →
        E.card ≤ r k m
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3_H2_R1.H1 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3_H2_R1_H1_R2
