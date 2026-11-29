import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3
import Mathlib.Data.Nat.Factorization.Basic

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1

open scoped Classical
open scoped BigOperators

def H1 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) → (1 + p ^ e).factorization 2 = 1

def H2 : Prop :=
  ∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧ ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H4 : Prop :=
  (∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) → (1 + p ^ e).factorization 2 = 1) →
  (∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧ ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)) →
  (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
  padicValNat 2 n ≤ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1
