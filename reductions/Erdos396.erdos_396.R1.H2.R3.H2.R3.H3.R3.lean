import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3
import Mathlib

/-!
# Auxiliary Structural Decomposition (`R3`) for `Erdos396.erdos_396.R1.H2.R3.H2.R3.H3`
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3

open Finset
open scoped BigOperators

/-- First unconditional divisibility invariant (`H1`). -/
def H1 : Prop :=
  ∀ n p j : ℕ, p.Prime → 1 ≤ j → 2 * (n / p ^ j) < (2 * n) / p ^ j → p ∣ n.centralBinom

/-- Second unconditional divisibility invariant (`H2`). -/
def H2 : Prop :=
  ∀ m p : ℕ, 9 ≤ m → p.Prime → m < p → (m.descFactorial 9).factorization p = 0

/-- Target step equipped with `H1` and `H2` (`H3`). -/
def H3 : Prop :=
  (∀ n p j : ℕ, p.Prime → 1 ≤ j → 2 * (n / p ^ j) < (2 * n) / p ^ j → p ∣ n.centralBinom) →
  (∀ m p : ℕ, 9 ≤ m → p.Prime → m < p → (m.descFactorial 9).factorization p = 0) →
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k < n ∧
  (∃ L : ℕ → ℕ, ∀ p : ℕ, p.Prime → p ≤ k →
  p ^ L p ∣ n + 1 ∧ ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ L p) ∧
  (∀ p : ℕ, p.Prime → k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
  padicValNat p (n - i) ≤
  ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)))

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3.H3 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3
