import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H1_R1

/-!
# Uniform lower and upper sum bounds and shift monotonicity (R2) for Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R1.H1.R1.H1

Credit: @DPS0340
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H1_R1_H1_R2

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
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ E : Finset (ZMod p),
        let α : ℝ := (E.card : ℝ) / (p : ℝ)
        let ind : ZMod p → ℝ := fun x => if x ∈ E then (1 : ℝ) else 0
        let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
        ((∑ x : ZMod p, ∑ d : ZMod p, ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d)) -
          α ^ 4 * (p : ℝ) ^ 2) ^ 8 ≤
          (15 : ℝ) ^ 8 * (p : ℝ) ^ 12 *
            (∑ x : ZMod p, ∑ u1 : ZMod p, ∑ u2 : ZMod p, ∑ u3 : ZMod p,
              f x * f (x + u1) * f (x + u2) * f (x + u3) *
                f (x + u1 + u2) * f (x + u1 + u3) * f (x + u2 + u3) * f (x + u1 + u2 + u3))
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H1_R1_H1_R2
