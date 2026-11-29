import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3

/-!
# Unitary Self-Coprimality, Mod-3 Shift Dichotomy, and 3-Adic Class Bound (`R3`)

Reduces `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R3.H3` by isolating three proved arithmetic invariants (`H1`, `H2`, `H3`) and equipping the target bound (`H4`) with all three on `n.primeFactors`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H3_R3

open scoped Classical
open scoped BigOperators

/-- Structural arithmetic invariant `H1`. -/
def H1 : Prop :=
  ∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)

/-- Structural arithmetic invariant `H2`. -/
def H2 : Prop :=
  ∀ p e : ℕ,
    (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)

/-- Structural arithmetic invariant `H3`. -/
def H3 : Prop :=
  ∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3

/-- Target `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R3.H3` equipped with `H1`, `H2`, and `H3`. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p ∈ n.primeFactors, Nat.Coprime (1 + p ^ n.factorization p) (p ^ n.factorization p)) →
    (∀ p ∈ n.primeFactors, (p % 3 = 2 ∧ Odd (n.factorization p) → 3 ∣ 1 + p ^ n.factorization p) ∧
      ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even (n.factorization p))) → ¬ 3 ∣ 1 + p ^ n.factorization p)) →
    (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤
      (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 3 →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 6 = 5 → 17 ≤ padicValNat 2 n →
    n.primeFactors.card % 2 = 1 →
    ∑ p ∈ (n.primeFactors.erase 2).erase 3, padicValNat 2 (1 + p ^ n.factorization p) + 1 =
      padicValNat 2 n →
    5 ∈ S → n.factorization 5 % 2 = 0 →
    (n.factorization 5 % 4 = 2 → 13 ∣ n) → (n.factorization 5 % 8 = 4 → 313 ∣ n) →
    (∃ r ∈ S, r % 3 = 2 ∧ r ∣ 2 ^ padicValNat 2 n + 1) →
    (5 ∣ padicValNat 2 n → 11 ∈ S) → (7 ∣ padicValNat 2 n → 43 ∣ n) →
    (11 ∣ padicValNat 2 n → 683 ∈ S) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2) →
    (∀ z ∈ S, z % 3 = 2 → n.factorization z % 2 = 0) →
    (∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 3 = 2 → ∃ r ∈ S, r % 3 = 2 ∧ r ∣ 2 ^ d + 1) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

-- H4: a = 5 mod 6 (odd number of distinct prime factors, a >= 23, forced r in S | 2^a + 1) and not 5 | n.

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3.H3 := by
  intro h1 h2 h3 h4
  obtain ⟨A, hA⟩ := h4
  exact ⟨A, fun n hn => hA n hn
    (fun p _ => h1 p (n.factorization p))
    (fun p _ => h2 p (n.factorization p))
    (h3 n.primeFactors n.factorization)⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H3_R3
