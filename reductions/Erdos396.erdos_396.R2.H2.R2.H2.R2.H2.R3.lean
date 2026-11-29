import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2

/-!
# Boundary binomial values, prime lower bound, and GCD divisibility (R3) for Erdos396.erdos_396.R2.H2.R2.H2.R2.H2

Credit: @DPS0340
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3

def H1 : Prop :=
  ∀ n : ℕ, n.choose 0 = 1 ∧ n.choose n = 1

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 2 ≤ p

def H3 : Prop :=
  (∀ n : ℕ, n.choose 0 = 1 ∧ n.choose n = 1) →
  (∀ p : ℕ, p.Prime → 2 ≤ p) →
  (
    ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
        (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
        ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ Finset.range T ∧
          E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
          ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p →
            (p ≤ 2 * k → p ∣ (M * (t + 1) - 1).descFactorial (k + 1) →
              ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)) ∧
            (2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ M * (t + 1) - 1 - i →
              ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j))
  )

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2.H2 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3
