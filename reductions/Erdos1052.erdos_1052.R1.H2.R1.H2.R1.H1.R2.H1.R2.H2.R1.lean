import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R2

/-!
# Euler Balance, Odd-Prime Support Cap, and 2-Adic Valuation Law (`R1`)

Reduces `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H1.R2.H2` by isolating three proved arithmetic invariants (`H1`, `H2`, `H3`) and equipping the target bound (`H4`) with all three on `n.primeFactors`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R1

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

/-- Target `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H1.R2.H2` equipped with `H1`, `H2`, and `H3`. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 →
    (∀ p ∈ n.primeFactors, p ≠ 2 → (Even (n.factorization p) ∨ p % 4 = 1) →
      (1 + p ^ n.factorization p).factorization 2 = 1) → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (∀ w ∈ S, 2100 ≤ w ∧ ¬ 3 ∣ 1 + w ^ n.factorization w) →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ 55 ≤ q ∧ q % 42 = 13 ∧ 7 ∣ 1 + q ∧
      ∀ r ∈ n.primeFactors.erase q, ¬ 7 ∣ 1 + r ^ n.factorization r) →
    (∃ z ∈ S, 2113 ≤ z ∧ z % 6 = 1 ∧ 3 ≤ n.factorization z ∧ Odd (n.factorization z) ∧
      1 + z ∣ 2 * n ∧ 19 ∣ 1 + z ^ n.factorization z ∧
      ∀ r ∈ n.primeFactors.erase z, ¬ 19 ∣ 1 + r ^ n.factorization r) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R2.H2 := by
  intro h1 h2 h3 h4
  obtain ⟨A, hA⟩ := h4
  refine ⟨A, fun n hn => ?_⟩
  have h1n := h1 n hn
  exact hA n hn h1n (h2 n h1n.1 h1n.2)
    (fun p hp hp2 he => h3 p (n.factorization p) (Nat.prime_of_mem_primeFactors hp) hp2 he)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R1
