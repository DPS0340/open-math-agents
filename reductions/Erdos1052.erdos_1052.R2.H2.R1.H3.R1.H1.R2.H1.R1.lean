import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2
import Mathlib

/-!
# 4-Hypothesis Structural Decomposition (`R1`) for `Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R2.H1`
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H1_R1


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
  ∀ d k : ℕ, Odd d → 1 < d → d < 2 ^ k → 2 ^ k < 2 * d →
  d.primeFactors.card = 1 →
  (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
  2 ^ k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q + 1))) →
  {a : ℕ | let u := 2^a+1
  let P := fun x : ℕ => x.primeFactors.filter (fun q => q ≠ 2 ∧ ¬q ∣ d)
  let step := fun F : Finset ℕ => F ∪ F.biUnion (fun z => P (1+z))
  let T := step^[a] (P u)
  max 5 k ≤ a ∧ a%24 ≠ 12 ∧ u.Coprime d ∧ Squarefree u ∧
  u*(∏ z ∈ T, (1+z)) = 2^(a+1-k)*d*(∏ z ∈ T, z)}.Finite

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2.H1 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H1_R1
