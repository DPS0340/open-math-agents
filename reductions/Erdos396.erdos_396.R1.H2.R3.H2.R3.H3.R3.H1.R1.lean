import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3

/-!
# Divisibility closure, binomial-factorial identity, and prime divisor splitting (R1) for Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R3.H1

Credit: @DPS0340
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R1

open Finset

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
    ∀ k : ℕ, 6 ≤ k → Even k → ∃ n : ℕ, k < n ∧ (Nat.factorial (k + 1)) ^ 2 ∣ n + 1 ∧
        ∀ p : ℕ, p.Prime → k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
          padicValNat p (n - i) ≤
            ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3.H1 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R1
