import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R2

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H4.R2.H3.R1

Substantive 4-hypothesis reduction of `Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H4.R2.H3` combining odd-part seed decomposition (`H1`), QR trichotomy across `a mod 4` (`H2`), and the rational abundancy pinch (`H3`), while eliminating
`padicValNat 2 n ≤ 2` directly in `main` into `max 2 A`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R2_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    1 ≤ padicValNat 2 n ∧
    n = 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) ∧
    Odd (n / 2 ^ padicValNat 2 n) ∧
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ padicValNat 2 n →
    (Odd (padicValNat 2 n) →
      3 ∈ n.primeFactors.erase 2 ∧
      ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) ∧
    (padicValNat 2 n % 4 = 2 →
      5 ∈ n.primeFactors.erase 2 ∧
      ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) ∧
    (4 ∣ padicValNat 2 n →
      ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 ∧ ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 ∧
      ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1)

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ padicValNat 2 n →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let Q := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    Disjoint P Q ∧ P ∪ Q = n.primeFactors.erase 2 ∧
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 ∧
    (4 / 3 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) ∧
    ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) < 2

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 3 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (Odd (n.factorization 3) → 2 ≤ (1 + 3 ^ n.factorization 3).factorization 2) →
    (Even (n.factorization 3) → (1 + 3 ^ n.factorization 3).factorization 2 = 1) →
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ padicValNat 2 n + 1 →
    1 ≤ R.card →
    (4 / 3 : ℚ) ≤
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + (p : ℚ)⁻¹)) →
    (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + (p : ℚ)⁻¹)) < 2 →
    ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p) <
      2 * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p →
    3 ≤ padicValNat 2 n →
    Odd (n / 2 ^ padicValNat 2 n) →
    (Odd (padicValNat 2 n) → 3 ∈ n.primeFactors.erase 2) →
    (4 / 3 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R2.H3 := by
  intro h1 h2 h3 h4
  obtain ⟨A, hA⟩ := h4
  refine ⟨max 2 A, fun n hn hnsq hodd h3n hq8 => ?_⟩
  dsimp only
  intro hsum h3o h3e hwt hR1 h2a h2b h2c
  by_cases hcut : padicValNat 2 n ≤ 2
  · exact hcut.trans (le_max_left 2 A)
  · have hge : 3 ≤ padicValNat 2 n := by omega
    obtain ⟨ha1_, _, hodd_part, _, _⟩ := h1 n hn
    obtain ⟨hqr1, _, _⟩ := h2 n hn ha1_
    obtain ⟨_, _, _, h43_, _⟩ := h3 n hn ha1_
    exact (hA n hn hnsq hodd h3n hq8 hsum h3o h3e hwt hR1 h2a h2b h2c hge hodd_part (fun h => (hqr1 h).1) h43_).trans (le_max_right 2 A)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R2_H3_R1
