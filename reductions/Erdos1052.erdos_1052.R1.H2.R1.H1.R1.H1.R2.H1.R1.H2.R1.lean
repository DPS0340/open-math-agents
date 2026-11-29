import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H1_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H1.R1.H2.R1

Substantive 4-hypothesis reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H1.R1.H2` combining odd-part seed decomposition (`H1`), QR trichotomy across `a mod 4` (`H2`), and the rational abundancy pinch (`H3`), while eliminating the
low-range cutoff directly in `main` into `max 42 E`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H1_R1_H2_R1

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
  ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    41 ≤ n.factorization 3 →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) →
    5 ∣ n →
    43 ≤ n.factorization 3 →
    Odd (n / 2 ^ padicValNat 2 n) →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    (Odd (padicValNat 2 n) → 3 ∈ n.primeFactors.erase 2) →
    (padicValNat 2 n % 4 = 2 → 5 ∈ n.primeFactors.erase 2) →
    (4 / 3 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    n.factorization 3 ≤ E

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H1_R1.H2 := by
  intro h1 h2 h3 h4
  obtain ⟨E, hE⟩ := h4
  refine ⟨max 42 E, fun n hn huniq h41 hd3 h5n => ?_⟩
  by_cases hcut : n.factorization 3 ≤ 42
  · exact hcut.trans (le_max_left 42 E)
  · have hge : 43 ≤ n.factorization 3 := by omega
    obtain ⟨ha1_, _, hodd_part, _, hsub_seed⟩ := h1 n hn
    obtain ⟨hqr1, hqr2, _⟩ := h2 n hn ha1_
    obtain ⟨_, _, _, h43_, _⟩ := h3 n hn ha1_
    exact (hE n hn huniq h41 hd3 h5n hge hodd_part hsub_seed (fun h => (hqr1 h).1) (fun h => (hqr2 h).1) h43_).trans (le_max_right 42 E)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H1_R1_H2_R1
