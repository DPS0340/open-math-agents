import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H1_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H1.R1.H2.R2

Substantive 4-hypothesis reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H1.R1.H2` combining split 2-adic valuation accounting (`H1`), universal mod-4/mod-8 valuation laws (`H2`), and weighted mod-8 Subbarao-Warren with integer subcriticality (`H3`), while eliminating
`padicValNat 2 n ≤ 3` directly in `main` into `max 3 A`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R2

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
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (Odd (n.factorization 5) → n.factorization 5 % 6 = 1) →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → padicValNat 2 n % 6 ≠ 5 → padicValNat 2 n % 10 ≠ 5 →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    8 ∣ n.factorization 5 →
    (∀ k ∈ ({19, 23, 24, 32} : Finset ℕ), ∀ t : ℕ, Odd t → n.factorization 5 ≠ 2^k*t) →
    (∀ m : ℕ, Odd m → m ∣ n.factorization 5 → m.divisors.card ≤ padicValNat 2 n) →
    Odd (padicValNat 2 n) →
    (∀ k ∈ ({7, 8, 9, 11, 13, 15, 16, 17} : Finset ℕ), ∀ t : ℕ, Odd t →
      n.factorization 5 ≠ 2^k*t) →
    (∀ t : ℕ, Odd t → n.factorization 5 ≠ 2^6*t) →
    4 ≤ padicValNat 2 n →
    (∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), 2 ≤ n.factorization q) →
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 → p % 8 = 7 → 3 ≤ (p + 1).factorization 2) →
    ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (p + 1) <
      2 * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H1_R1.H2 := by
  intro h1 h2 h3 h4
  obtain ⟨A, hA⟩ := h4
  refine ⟨max 3 A, fun n hn x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 => ?_⟩
  by_cases hcut : padicValNat 2 n ≤ 3
  · exact hcut.trans (le_max_left 3 A)
  · have hge : 4 ≤ padicValNat 2 n := by omega
    obtain ⟨_, hQge2_, _⟩ := h1 n hn
    obtain ⟨_, hv2_8, _, _⟩ := h2 n hn
    obtain ⟨_, hsubc⟩ := h3 n hn
    exact (hA n hn x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 hge hQge2_ hv2_8 hsubc).trans (le_max_right 3 A)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R2
