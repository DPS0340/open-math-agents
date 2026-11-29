import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1

/-!
# Two-adic valuation laws for odd prime powers and Fermat-type seeds (R2) for Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1.H3

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H3_R2

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) → (1 + p ^ e).factorization 2 = 1

def H2 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 → p % 4 = 3 → Odd e → 2 ≤ (1 + p ^ e).factorization 2

def H3 : Prop :=
  ∀ a : ℕ, 1 ≤ a → (1 + 2 ^ a).factorization 2 = 0 ∧ Odd (2 ^ a + 1)

def H4 : Prop :=
  (∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) → (1 + p ^ e).factorization 2 = 1) →
  (∀ p e : ℕ, p.Prime → p ≠ 2 → p % 4 = 3 → Odd e → 2 ≤ (1 + p ^ e).factorization 2) →
  (∀ a : ℕ, 1 ≤ a → (1 + 2 ^ a).factorization 2 = 0 ∧ Odd (2 ^ a + 1)) →
  (
    ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
        let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
        let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
        let T := S.filter (fun p => ∃ r ∈ S, r ∣ p + 1)
        let A := T.filter (fun p => ∃ q ∈ R, q ∣ p + 1)
        let w := fun p : ℕ => ∏ q ∈ R, q ^ (p + 1).factorization q
        4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
          ∀ p ∈ A, w p ≤ K
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H3_R2
