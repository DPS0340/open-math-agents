import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2

/-!
# Divisibility closure, binomial-factorial identity, and prime divisor splitting (R1) for Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R2.H1

Credit: @DPS0340
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R1

open Finset Filter

def H1 : Prop :=
  ∀ a b : ℕ, a ∣ b → ∀ c : ℕ, a ∣ b * c

def H2 : Prop :=
  ∀ n k : ℕ, k ≤ n → n.choose k * k.factorial * (n - k).factorial = n.factorial

def H3 : Prop :=
  ∀ p a b : ℕ, p.Prime → p ∣ a * b → p ∣ a ∨ p ∣ b

def H4 : Prop :=
  (∀ a b : ℕ, a ∣ b → ∀ c : ℕ, a ∣ b * c) →
  (∀ n k : ℕ, k ≤ n → n.choose k * k.factorial * (n - k).factorial = n.factorial) →
  (∀ p a b : ℕ, p.Prime → p ∣ a * b → p ∣ a ∨ p ∣ b) →
  (
    ∀ k L B₀ : ℕ, 0 < L → ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ B₀ ≤ B ∧
        ∀ M : ℕ, k+1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
        ∃ D : ℕ, 0 < D ∧ ∀ H : ℕ, ∃ m ≥ H, ∃ A : Finset ℕ,
          A ⊆ range (4^m) ∧
          4^m+D*(L*((k+1)*(4^m/B))) ≤ D*A.card ∧
          ∀ t ∈ A, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
            p ∣ M*(t+1)-1-i → p^2 ≤ 2*(M*(t+1)-1)
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2.H1 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R1
