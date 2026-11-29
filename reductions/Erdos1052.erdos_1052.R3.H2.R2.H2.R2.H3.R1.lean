import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2

/-!
# Seed odd-part divisibility and prime-support embedding for Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3

We reduce `Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3` into three steps:
- `H1`: `1 ≤ padicValNat 2 n`, `2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n`, and
  `Odd (2 ^ padicValNat 2 n + 1)`.
- `H2`: `(2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2` and `3 ≤ 2 ^ a + 1`.
- `H3`: target bound carrying seed odd-part divisibility and prime-support embedding.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1

/-- `1 ≤ a`, seed odd-part divisibility `2 ^ a + 1 ∣ n / 2 ^ a`, and `Odd (2 ^ a + 1)`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    1 ≤ padicValNat 2 n ∧
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧
    Odd (2 ^ padicValNat 2 n + 1)

/-- Seed prime support embedding `(2 ^ a + 1).primeFactors ⊆ n.primeFactors.erase 2` and `3 ≤ 2 ^ a + 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ padicValNat 2 n →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 ∧
    3 ≤ 2 ^ padicValNat 2 n + 1

/-- Target bound carrying seed odd-part divisibility and prime-support embedding. -/
def H3 : Prop :=
  (∀ p e : ℕ,
    (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)) →
  (∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3) →
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    3 ≤ 2 ^ padicValNat 2 n + 1 →
    n.primeFactors.card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2.H3 := by
  intro h1 h2 h3 hp1 hp2
  obtain ⟨K, hB⟩ := h3 hp1 hp2
  refine ⟨K, fun n hn => ?_⟩
  obtain ⟨ha1, hseed, _⟩ := h1 n hn
  obtain ⟨hsub, h3ge⟩ := h2 n hn ha1 hseed
  exact hB n hn hseed hsub h3ge

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1
