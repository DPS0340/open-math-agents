import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R2

/-!
# Subset cardinality, reciprocal-sum nonnegativity, and disjoint union additivity (R1) for Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R2.H1.R2.H1

Credit: @DPS0340
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R2_H1_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ A B : Finset ℕ, A ⊆ B → A.card ≤ B.card

def H2 : Prop :=
  ∀ A : Finset ℕ, 0 ≤ ∑ n ∈ A, (1 : ℝ) / n

def H3 : Prop :=
  ∀ A B : Finset ℕ, Disjoint A B → (A ∪ B).card = A.card + B.card

def H4 : Prop :=
  (∀ A B : Finset ℕ, A ⊆ B → A.card ≤ B.card) →
  (∀ A : Finset ℕ, 0 ≤ ∑ n ∈ A, (1 : ℝ) / n) →
  (∀ A B : Finset ℕ, Disjoint A B → (A ∪ B).card = A.card + B.card) →
  (
    ∀ k m : ℕ, 2 ≤ k → 0 < m → ∀ E : Finset (ZMod m),
        (¬ ∃ a d : ZMod m, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod m) * d ∈ E) →
        E.card ≤ r k m
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R2.H1 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R2_H1_R1
