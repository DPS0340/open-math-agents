import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1

/-!
# Coprimality, prime-factorization reconstruction, and odd-prime cardinality cap (R1) for Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R1.H2

We reduce `Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R1.H2` into four hypotheses (`H1`, `H2`, `H3` proved; `H4` open):
- `H1`: Adjacent prime-power coprimality `Nat.Coprime (1 + p ^ e) (p ^ e)`.
- `H2`: Prime-factorization product identity `∏ p ∈ n.primeFactors, p ^ n.factorization p = n`.
- `H3`: Odd-prime cardinality bound `(n.primeFactors.erase 2).card ≤ n.factorization 2 + 1`.
- `H4`: `Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R1.H2` equipped with `H1`, `H2`, and `H3`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H2_R1

/-- Adjacent prime-power coprimality `Nat.Coprime (1 + p ^ e) (p ^ e)`. -/
def H1 : Prop :=
  ∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)

/-- Prime-factorization product identity `∏ p ∈ n.primeFactors, p ^ n.factorization p = n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, p ^ n.factorization p = n

/-- Odd-prime cardinality bound `(n.primeFactors.erase 2).card ≤ n.factorization 2 + 1`. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n → (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

/-- Open core equipped with `H1`, `H2`, and `H3`. -/
def H4 : Prop :=
  (∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)) →
  (∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, p ^ n.factorization p = n) →
  (∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n → (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1) →
  (
    ∀ c a : ℕ, Odd c → 5 ≤ a → ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
        (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * ∏ q ∈ S, q ∧
        ∀ r ∈ S, r ∣ 2 ^ a + 1 ∨ r ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) ∨
          ∃ p ∈ S, r < p ∧ r ∣ 1 + p
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H2_R1
