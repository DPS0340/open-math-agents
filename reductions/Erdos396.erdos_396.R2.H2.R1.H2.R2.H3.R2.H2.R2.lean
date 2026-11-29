import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2

/-!
# Factorial positivity, binomial symmetry, and positive divisor order (R2) for Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R2.H2

Credit: @DPS0340
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R2

open Finset Filter

def H1 : Prop :=
  ∀ n : ℕ, 0 < n.factorial

def H2 : Prop :=
  ∀ n k : ℕ, k ≤ n → n.choose (n - k) = n.choose k

def H3 : Prop :=
  ∀ a b : ℕ, 0 < b → a ∣ b → a ≤ b

def H4 : Prop :=
  (∀ n : ℕ, 0 < n.factorial) →
  (∀ n k : ℕ, k ≤ n → n.choose (n - k) = n.choose k) →
  (∀ a b : ℕ, 0 < b → a ∣ b → a ≤ b) →
  (
    ∀ k : ℕ, ∃ L B₀ : ℕ, 0 < L ∧ ∀ B ≥ B₀, 2 ≤ B → k < B →
        ∀ M : ℕ, k+1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
        ∀ C : ℕ, 2 ≤ C → ∃ H : ℕ, ∀ m ≥ H,
          let smooth (t : ℕ) := ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
            p ∣ M*(t+1)-1-i → p^2 ≤ 2*(M*(t+1)-1)
          ∃ I : Finset ℕ, I ⊆ range (4^m) ∧ (∀ t ∈ I, smooth t) ∧
            (∀ t ∈ I, ∀ p : ℕ, p.Prime → B < p → p < 2^(m-m/C) → ∀ i ≤ k,
              p ∣ M*(t+1)-1-i → ∃ r : ℕ, p ≤ 2*(((M*(t+1)-1)/p^r)%p)) ∧
            ∀ A : Finset ℕ, A ⊆ range (4^m) → (∀ t ∈ A, smooth t) → A.card ≤ L*I.card
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R2
