import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2
import Mathlib

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2_H3_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ 2 ∣ n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1

def H3 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 →
    2 ∣ 1 + p ^ e ∧ Nat.Coprime (1 + p ^ e) (p ^ e)

def H4 : Prop :=
  (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ 2 ∣ n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
  (∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1) →
  (∀ p e : ℕ, p.Prime → p ≠ 2 →
    2 ∣ 1 + p ^ e ∧ Nat.Coprime (1 + p ^ e) (p ^ e)) →
  ((∀ p e : ℕ,
    (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)) →
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    1 ≤ padicValNat 2 n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
    (1 + 2 ^ padicValNat 2 n) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
      2 ^ (padicValNat 2 n + 1) * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p →
    ((n.primeFactors.erase 2).filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤
      (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)).factorization 3 →
    (n.primeFactors.erase 2).card ≤ K)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2.H3 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2_H3_R1
