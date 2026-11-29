import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R2

/-!
# Unitary Self-Coprimality, Mod-3 Shift Dichotomy, and 3-Adic Class Bound (`R2`)

Reduces `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R2.H3` by isolating three proved arithmetic invariants (`H1`, `H2`, `H3`) and equipping the target bound (`H4`) with all three on `n.primeFactors`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R2_H3_R2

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

/-- Target `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R2.H3` equipped with `H1`, `H2`, and `H3`. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p ∈ n.primeFactors, Nat.Coprime (1 + p ^ n.factorization p) (p ^ n.factorization p)) →
    (∀ p ∈ n.primeFactors, (p % 3 = 2 ∧ Odd (n.factorization p) → 3 ∣ 1 + p ^ n.factorization p) ∧
      ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even (n.factorization p))) → ¬ 3 ∣ 1 + p ^ n.factorization p)) →
    (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤
      (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 3 → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n →
    2 ≤ S.card →
    (padicValNat 2 n % 128 = 64 → 67280421310721 ^ 8 ∣ n ∧ (274177 ^ 4 ∣ n ∨ 137089 ^ 8 ∣ n)) →
    (padicValNat 2 n % 256 = 128 → 59649589127497217 ^ 16 ∣ n ∧
      (5704689200685129054721 ^ 8 ∣ n ∨ 407477800048937789623 ^ 4 ∣ n)) →
    padicValNat 2 n % 42656 ≠ 21328 → padicValNat 2 n % 38272 ≠ 19136 →
    padicValNat 2 n % 26880 ≠ 13440 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R2.H3 := by
  intro h1 h2 h3 h4
  obtain ⟨A, hA⟩ := h4
  exact ⟨A, fun n hn => hA n hn
    (fun p _ => h1 p (n.factorization p))
    (fun p _ => h2 p (n.factorization p))
    (h3 n.primeFactors n.factorization)⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R2_H3_R2
