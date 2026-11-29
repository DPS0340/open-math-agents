import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3

/-!
# Euler Balance, Odd-Prime Support Cap, and 2-Adic Valuation Law (`R2`)

Reduces `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R3.H4` by isolating three proved arithmetic invariants (`H1`, `H2`, `H3`) and equipping the target bound (`H4`) with all three on `n.primeFactors`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H4_R2

open scoped Classical
open scoped BigOperators

/-- Structural arithmetic invariant `H1`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

/-- Structural arithmetic invariant `H2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

/-- Structural arithmetic invariant `H3`. -/
def H3 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1

/-- Target `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R3.H4` equipped with `H1`, `H2`, and `H3`. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 →
    (∀ p ∈ n.primeFactors, p ≠ 2 → (Even (n.factorization p) ∨ p % 4 = 1) →
      (1 + p ^ n.factorization p).factorization 2 = 1) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    3 ∈ S → 2 ≤ n.factorization 3 →
    (n.factorization 3 % 4 = 2 → 5 ∣ n) → (n.factorization 3 % 8 = 4 → 41 ∣ n) →
    (n.factorization 3 % 16 = 8 → 17 ∣ n ∧ 193 ∣ n) →
    (n.factorization 3 % 6 = 3 → 7 ∣ n) → (n.factorization 3 % 10 = 5 → 61 ∣ n) →
    (n.factorization 3 % 14 = 7 → 547 ∣ n) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 2 = 0 → 2 ≤ padicValNat 2 n →
    (∃ c ∈ n.primeFactors, c ≠ 2 ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1) →
    (padicValNat 2 n % 4 = 2 → 5 ∣ n) → (padicValNat 2 n % 8 = 4 → 17 ∣ n) →
    (padicValNat 2 n % 16 = 8 → 257 ∣ n) → (padicValNat 2 n % 32 = 16 → 65537 ∣ n) →
    (∃ q1 ∈ n.primeFactors, ∃ q2 ∈ n.primeFactors, q1 ≠ q2 ∧ q1 ≠ 2 ∧ q2 ≠ 2 ∧
      q1 % 3 = 2 ∧ q2 % 3 = 2 ∧ n.factorization q1 % 2 = 1 ∧ n.factorization q2 % 2 = 1 ∧
      q1 % 9 ≠ 8 ∧ q2 % 9 ≠ 8 ∧ ¬ 3 ∣ n.factorization q1 ∧ ¬ 3 ∣ n.factorization q2) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3.H4 := by
  intro h1 h2 h3 h4
  obtain ⟨A, hA⟩ := h4
  refine ⟨A, fun n hn => ?_⟩
  have h1n := h1 n hn
  exact hA n hn h1n (h2 n h1n.1 h1n.2)
    (fun p hp hp2 he => h3 p (n.factorization p) (Nat.prime_of_mem_primeFactors hp) hp2 he)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H4_R2
