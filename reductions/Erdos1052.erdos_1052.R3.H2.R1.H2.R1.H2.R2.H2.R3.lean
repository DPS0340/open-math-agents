import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2

/-!
# Three-adic parity laws and seed odd-part divisibility (R3) for Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R3

def H1 : Prop :=
  ∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧ ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)

def H2 : Prop :=
  ∀ (P : Finset ℕ) (e : ℕ → ℕ), (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3

def H3 : Prop :=
  ∀ n : ℕ, 1 ≤ n.factorization 2 → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n → 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2

def H4 : Prop :=
  (∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧ ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)) →
  (∀ (P : Finset ℕ) (e : ℕ → ℕ), (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3) →
  (∀ n : ℕ, 1 ≤ n.factorization 2 → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n → 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2) →
  (
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
        padicValNat 2 n ≤ A
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R3
