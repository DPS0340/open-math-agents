import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H2.R1.H2.R2

Substantive 4-hypothesis reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H2.R1.H2` combining split 2-adic valuation accounting (`H1`), mod-4/mod-8 valuation laws (`H2`), and weighted mod-8 SW with subcriticality (`H3`), while eliminating the
low-range cutoff directly in `main` into `max 3 C`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R2

open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let Q := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (∑ p ∈ P, (p + 1).factorization 2) + (∑ q ∈ Q, (1 + q ^ n.factorization q).factorization 2) =
      padicValNat 2 n + 1 ∧
    (∀ q ∈ Q, 2 ≤ n.factorization q) ∧
    (∀ q ∈ Q, 1 ≤ (1 + q ^ n.factorization q).factorization 2)

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 → p % 4 = 3 → 2 ≤ (p + 1).factorization 2) ∧
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 → p % 8 = 7 → 3 ≤ (p + 1).factorization 2) ∧
    (∀ q ∈ n.primeFactors.erase 2, q % 4 = 1 → (1 + q ^ n.factorization q).factorization 2 = 1) ∧
    (∀ q ∈ n.primeFactors.erase 2, Even (n.factorization q) → (1 + q ^ n.factorization q).factorization 2 = 1)

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let Q := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (P.filter (fun p => p % 8 = 7)).card + (P.filter (fun p => p % 4 = 3)).card +
      P.card + Q.card ≤ padicValNat 2 n + 1 ∧
    ∏ p ∈ P, (p + 1) < 2 * ∏ p ∈ P, p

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
    4 ≤ ∑ p ∈ (((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))).filter (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2)).filter (fun p => ¬ z ∣ p + 1 ∧ ∃ q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), q ∣ p + 1), (p + 1).factorization 2 →
    (∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), 2 ≤ n.factorization q) →
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 → p % 8 = 7 → 3 ≤ (p + 1).factorization 2) →
    ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (p + 1) <
      2 * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p →
    ∑ p ∈ (((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))).filter (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2)).filter (fun p => ¬ z ∣ p + 1 ∧ ∃ q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), q ∣ p + 1), (p + 1).factorization 2 ≤ C

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R1.H2 := by
  intro h1 h2 h3 h4
  obtain ⟨C, hV⟩ := h4
  refine ⟨max 3 C, fun n hn z hzp hz5 hz2100 huniq hz3 hz5c hz7c => ?_⟩
  by_cases hcut : ∑ p ∈ (((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))).filter (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2)).filter (fun p => ¬ z ∣ p + 1 ∧ ∃ q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), q ∣ p + 1), (p + 1).factorization 2 ≤ 3
  · exact hcut.trans (le_max_left 3 C)
  · have hge : 4 ≤ ∑ p ∈ (((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))).filter (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2)).filter (fun p => ¬ z ∣ p + 1 ∧ ∃ q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), q ∣ p + 1), (p + 1).factorization 2 := by omega
    obtain ⟨_, hQge2_, _⟩ := h1 n hn
    obtain ⟨_, hv2_8, _, _⟩ := h2 n hn
    obtain ⟨_, hsubc⟩ := h3 n hn
    exact (hV n hn z hzp hz5 hz2100 huniq hz3 hz5c hz7c hge hQge2_ hv2_8 hsubc).trans (le_max_right 3 C)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R2
