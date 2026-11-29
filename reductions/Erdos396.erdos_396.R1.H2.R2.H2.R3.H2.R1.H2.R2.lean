import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1

/-!
# Factorial positivity, binomial symmetry, and positive divisor order (R2) for Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R1.H2

Credit: @DPS0340
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R2

open Finset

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
    ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k + 1 ≤ n ∧
        (∀ p : ℕ, p.Prime → p ≤ k + 1 →
          (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤
            ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))) ∧
        (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k →
          (n - i).factorization p ≤
            ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))) ∧
        (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
          (n - i).factorization p ≤
            ∑ j ∈ Icc 1 (Nat.log p (2 * ((n - i) / p ^ (n - i).factorization p))),
              ((2 * ((n - i) / p ^ (n - i).factorization p)) / p ^ j -
                2 * (((n - i) / p ^ (n - i).factorization p) / p ^ j)))
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R2
