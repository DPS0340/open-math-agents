import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H1.R1.H2.R1

Substantive 4-hypothesis reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H1.R1.H2` combining odd-part seed decomposition (`H1`), QR trichotomy across `a mod 4` (`H2`), and the rational abundancy pinch (`H3`), while eliminating the
low-range cutoff directly in `main` into `max 1 K`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1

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
  ∃ K : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    let f := fun q : ℕ => 1 + q ^ n.factorization q
    let d := ∑ q ∈ n.primeFactors, ∏ t ∈ n.primeFactors.erase q, f t
    2 ≤ ((n.gcd d).primeFactors.filter (fun p => p ∈ S ∧ 2 ≤ ((n.primeFactors.erase p).filter (fun q => p ∣ f q)).card)).card →
    Odd (n / 2 ^ padicValNat 2 n) →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    (Odd (padicValNat 2 n) → 3 ∈ n.primeFactors.erase 2) →
    (padicValNat 2 n % 4 = 2 → 5 ∈ n.primeFactors.erase 2) →
    (4 / 3 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    ((n.gcd d).primeFactors.filter (fun p => p ∈ S ∧ 2 ≤ ((n.primeFactors.erase p).filter (fun q => p ∣ f q)).card)).card ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  obtain ⟨K, hK⟩ := h4
  refine ⟨max 1 K, fun n hn hnsq S hS hns => ?_⟩
  dsimp only
  let f := fun q : ℕ => 1 + q ^ n.factorization q
  let d := ∑ q ∈ n.primeFactors, ∏ t ∈ n.primeFactors.erase q, f t
  by_cases hcut : ((n.gcd d).primeFactors.filter (fun p => p ∈ S ∧ 2 ≤ ((n.primeFactors.erase p).filter (fun q => p ∣ f q)).card)).card ≤ 1
  · exact hcut.trans (le_max_left 1 K)
  · have hge : 2 ≤ ((n.gcd d).primeFactors.filter (fun p => p ∈ S ∧ 2 ≤ ((n.primeFactors.erase p).filter (fun q => p ∣ f q)).card)).card := by omega
    obtain ⟨ha1_, _, hodd_part, _, hsub_seed⟩ := h1 n hn
    obtain ⟨hqr1, hqr2, _⟩ := h2 n hn ha1_
    obtain ⟨_, _, _, h43_, _⟩ := h3 n hn ha1_
    exact (hK n hn hnsq S hS hns hge hodd_part hsub_seed (fun h => (hqr1 h).1) (fun h => (hqr2 h).1) h43_).trans (le_max_right 1 K)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1
