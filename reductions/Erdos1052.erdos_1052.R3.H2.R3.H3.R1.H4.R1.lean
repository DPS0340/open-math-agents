import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1
import Mathlib

/-!
# 4-Hypothesis Structural Decomposition (`R1`) for `Erdos1052.erdos_1052.R3.H2.R3.H3.R1.H4`
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R1


open Finset
open scoped BigOperators

/-- First unconditional invariant (`H1`). -/
def H1 : Prop :=
  ∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)

/-- Second unconditional invariant (`H2`). -/
def H2 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1

/-- Third unconditional invariant (`H3`). -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

/-- Target step equipped with `H1`, `H2`, and `H3` (`H4`). -/
def H4 : Prop :=
  (∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)) →
  (∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1) →
  (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
  ∃ B : ℕ, ∀ n : ℕ, 0 < n →
  ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
  1 ≤ n.factorization 2 →
  n.factorization 2 + 1 =
  (n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1))).card +
  ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1)),
  (1 + p ^ n.factorization p).factorization 2 →
  2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 →
  (∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1)),
  p % 4 = 3 ∧ Odd (n.factorization p) ∧ 2 ≤ (1 + p ^ n.factorization p).factorization 2) →
  (n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1))).card ≤ B ∧
  ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1)),
  (1 + p ^ n.factorization p).factorization 2 ≤ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1.H4 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R1
