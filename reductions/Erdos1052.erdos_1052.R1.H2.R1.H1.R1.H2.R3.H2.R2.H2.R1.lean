import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R2

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H2.R2.H2.R1

Substantive 4-hypothesis reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H2.R2.H2` combining odd-part seed decomposition (`H1`), QR trichotomy across `a mod 4` (`H2`), and the rational abundancy pinch (`H3`), while eliminating the
low-range cutoff directly in `main` into `max 2 C`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R2_H2_R1

open scoped Classical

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
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
        n.factorization 5 % (2 * d) ≠ d) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
    let w := fun p : ℕ => (p + 1).factorization 2
    let S := P.filter fun p => p + 1 ≠ 2 ^ w p
    let good := fun p : ℕ => p % 3 = 1 ∧ ∀ q ∈ (ordCompl[z] (ordCompl[2] (p + 1))).primeFactors, q % 3 = 1
    let supplied := fun p : ℕ => (¬ p ∣ 1 + z ^ (n.factorization z)) ∧ ((w p = 2 ∧ p ∣ 2 ^ (n.factorization 2) + 1) ∨ ∃ q ∈ P, p < q ∧ p ∣ q + 1)
    3 ≤ (S.filter (fun p => good p ∧ Even (w p) ∧ z % 3 = 2 ∧ Odd ((p + 1).factorization z) ∧ supplied p)).sum w →
    Odd (n / 2 ^ padicValNat 2 n) →
    (Odd (padicValNat 2 n) → 3 ∈ n.primeFactors.erase 2) →
    (4 / 3 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    (S.filter (fun p => good p ∧ Even (w p) ∧ z % 3 = 2 ∧ Odd ((p + 1).factorization z) ∧ supplied p)).sum w ≤ C

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R2.H2 := by
  intro h1 h2 h3 h4
  obtain ⟨C, hC⟩ := h4
  refine ⟨max 2 C, fun n hn z hzp hz5 hz2100 huniq hz3 hz5c hz7c => ?_⟩
  dsimp only
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  let w := fun p : ℕ => (p + 1).factorization 2
  let S := P.filter fun p => p + 1 ≠ 2 ^ w p
  let good := fun p : ℕ => p % 3 = 1 ∧ ∀ q ∈ (ordCompl[z] (ordCompl[2] (p + 1))).primeFactors, q % 3 = 1
  let supplied := fun p : ℕ => (¬ p ∣ 1 + z ^ (n.factorization z)) ∧ ((w p = 2 ∧ p ∣ 2 ^ (n.factorization 2) + 1) ∨ ∃ q ∈ P, p < q ∧ p ∣ q + 1)
  by_cases hcut : (S.filter (fun p => good p ∧ Even (w p) ∧ z % 3 = 2 ∧ Odd ((p + 1).factorization z) ∧ supplied p)).sum w ≤ 2
  · exact hcut.trans (le_max_left 2 C)
  · have hge : 3 ≤ (S.filter (fun p => good p ∧ Even (w p) ∧ z % 3 = 2 ∧ Odd ((p + 1).factorization z) ∧ supplied p)).sum w := by omega
    obtain ⟨ha1_, _, hodd_part, _, _⟩ := h1 n hn
    obtain ⟨hqr1, _, _⟩ := h2 n hn ha1_
    obtain ⟨_, _, _, h43_, _⟩ := h3 n hn ha1_
    exact (hC n hn z hzp hz5 hz2100 huniq hz3 hz5c hz7c hge hodd_part (fun h => (hqr1 h).1) h43_).trans (le_max_right 2 C)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R2_H2_R1
