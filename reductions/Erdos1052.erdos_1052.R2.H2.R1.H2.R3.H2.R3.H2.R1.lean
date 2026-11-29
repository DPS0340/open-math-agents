import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3

/-!
# Coprimality, prime-factorization reconstruction, and odd-prime cardinality cap (R1) for Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R3.H2

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H2_R1

open OMA.R_Erdos1052_erdos_1052_R2_H2_R1.Graham1052

def H1 : Prop :=
  ∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, p ^ n.factorization p = n

def H3 : Prop :=
  ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n → (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

def H4 : Prop :=
  (∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)) →
  (∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, p ^ n.factorization p = n) →
  (∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n → (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1) →
  (
    ∀ q k₀ j : ℕ, q.Prime → 5 ≤ q → 2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < q ^ j →
        Even (orderOf (2 : ZMod q)) →
        let d := orderOf (2 : ZMod q) / 2
        let v₀ := (2 ^ d + 1).factorization q
        let D₀ := ordCompl[q] (2 ^ d + 1)
        v₀ ≤ j → Squarefree D₀ →
        (∃ T₀ : Finset ℕ, D₀.primeFactors ⊆ T₀ ∧
          (∀ p ∈ T₀, p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
          (∀ p ∈ T₀, ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + p → r ∈ T₀) ∧
          Squarefree (D₀ * ∏ p ∈ T₀, ordCompl[q] (ordCompl[2] (1 + p))) ∧
          v₀ + ∑ p ∈ T₀, (1 + p).factorization q ≤ j ∧
          ∏ p ∈ T₀, (1 + 1 / (p : ℚ)) < (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1)) →
        (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤
          ((16777216 : ℚ) / 5803245) *
            min (((q : ℚ) / ((q : ℚ) - 1)) ^ (j - v₀))
              (∏ t ∈ Finset.Icc 1 (j - v₀), ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2))) →
        ∃ M : ℕ, ∀ m : ℕ, ∀ S' : Finset ℕ,
          k₀ ≤ d * m → Odd m → m.factorization q ≤ j - v₀ →
          Squarefree (ordCompl[q] (2 ^ (d * m) + 1)) →
          1 ≤ S'.card → S'.card ≤ d * m + 1 - k₀ →
          (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
          D₀ ∣ ∏ p ∈ S', p →
          ordCompl[q] (2 ^ (d * m) + 1) ∣ ∏ p ∈ S', p →
          (2 ^ (d * m) + 1) * (∏ p ∈ S', (1 + p)) =
            2 ^ (d * m + 1 - k₀) * q ^ j * ∏ p ∈ S', p →
          S'.card ≤ M
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H2_R1
