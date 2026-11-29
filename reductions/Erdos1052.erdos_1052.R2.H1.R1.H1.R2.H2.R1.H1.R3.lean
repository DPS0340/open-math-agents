import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1

/-!
# Three-adic parity laws and seed odd-part divisibility (R3) for Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H1

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R3

def H1 : Prop :=
  ∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧ ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)

def H2 : Prop :=
  ∀ (P : Finset ℕ) (e : ℕ → ℕ), (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3

def H3 : Prop :=
  ∀ n : ℕ, 1 ≤ n.factorization 2 → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n → 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2

def H4 : Prop :=
  (∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧ ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)) →
  (∀ (P : Finset ℕ) (e : ℕ → ℕ), (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3) →
  (∀ n : ℕ, 1 ≤ n.factorization 2 → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n → 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2) →
  (
    ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
        let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
        let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
        let c := ∏ p ∈ R, p ^ n.factorization p
        let a := n.factorization 2
        let F := 2^(2^a.factorization 2)+1
        4 ≤ S.card → R.Nonempty → 4 ≤ a → 1 < ordCompl[2] a →
          (∏ p ∈ c.primeFactors.filter (fun p => p ∣ F),
            p ^ min (c.factorization p) ((ordCompl[2] a).factorization p)) ≤ B
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1.H1 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R3
