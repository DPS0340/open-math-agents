import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3

/-!
# Seed odd-part divisibility and prime-support embedding for Erdos1052.erdos_1052.R2.H1.R3.H2.R3.H3

We reduce `Erdos1052.erdos_1052.R2.H1.R3.H2.R3.H3` into three steps:
- `H1`: `3 ≤ n.factorization 2`, `2 ^ a + 1 ∣ n / 2 ^ a`, and `9 ≤ 2 ^ a + 1`.
- `H2`: `(2 ^ a + 1).primeFactors ⊆ n.primeFactors.erase 2`, `Odd (2 ^ a + 1)`, and `n.factorization 2 = padicValNat 2 n`.
- `H3`: uniform relative deficit gap carrying these seed invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R1

/-- Lower bound `3 ≤ a`, seed odd-part divisibility `2 ^ a + 1 ∣ n / 2 ^ a`, and `9 ≤ 2 ^ a + 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    3 ≤ n.factorization 2 ∧
    2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 ∧
    9 ≤ 2 ^ n.factorization 2 + 1

/-- Seed prime support embedding, oddness of `2 ^ a + 1`, and `n.factorization 2 = padicValNat 2 n`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ≤ n.factorization 2 →
    2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 ∧
    Odd (2 ^ n.factorization 2 + 1) ∧
    n.factorization 2 = padicValNat 2 n

/-- Uniform relative deficit gap carrying seed odd-part divisibility and prime support embedding. -/
def H3 : Prop :=
  ∀ c : ℕ, ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      3 ≤ n.factorization 2 → (R \ U).card + U.card + 3 ≤ n.factorization 2 →
      let w := ∏ p ∈ n.primeFactors \ (R \ U), (1 + 1 / (p : ℚ) ^ n.factorization p)
      (∀ Y : ℕ, 3 ≤ Y → (∀ q ∈ R \ U, Y ^ 2 ≤ q ^ n.factorization q) →
        (2 : ℚ) ≤ w * (1 + 3 / (2 * (Y : ℚ) - 3))) →
      w < 2 →
      2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 →
      (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
      9 ≤ 2 ^ n.factorization 2 + 1 →
      w * (1 + 1 / ((D : ℚ) + 1)) ≤ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3.H3 := by
  intro h1 h2 h3 c
  obtain ⟨D, hD⟩ := h3 c
  refine ⟨D, fun n hn h4 => ?_⟩
  dsimp only
  intro U hUR hc hord ha3 hcnt hcut hw
  obtain ⟨ha3', hseed, h9⟩ := h1 n hn h4
  obtain ⟨hsub, _, _⟩ := h2 n hn ha3' hseed
  exact hD n hn h4 U hUR hc hord ha3 hcnt hcut hw hseed hsub h9

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R1
