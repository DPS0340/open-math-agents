import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2
import Mathlib

/-!
# 4-Hypothesis Structural Decomposition (`R2`) for `Erdos1052.erdos_1052.R3.H2.R3.H3.R2.H4`
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R2


open Finset
open scoped BigOperators

/-- First unconditional invariant (`H1`). -/
def H1 : Prop :=
  ∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)

/-- Second unconditional invariant (`H2`). -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

/-- Third unconditional invariant (`H3`). -/
def H3 : Prop :=
  ∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3

/-- Target step equipped with `H1`, `H2`, and `H3` (`H4`). -/
def H4 : Prop :=
  (∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)) →
  (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
  (∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3) →
  ∃ B : ℕ, ∀ n : ℕ, 0 < n →
  ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
  1 ≤ n.factorization 2 →
  (n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1))).card +
  2 * (n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1))).card ≤
  n.factorization 2 + 1 →
  (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
  (∀ q ∈ n.primeFactors.erase 2,
  q ^ n.factorization q ∣
  (1 + 2 ^ n.factorization 2) *
  ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r)) →
  (n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1))).card ≤ B ∧
  ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1)),
  (1 + p ^ n.factorization p).factorization 2 ≤ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2.H4 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R2
