import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R3.H1.R2

Substantive 4-hypothesis reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R3.H1` combining split 2-adic valuation accounting (`H1`), universal mod-4/mod-8 valuation laws (`H2`), and weighted mod-8 Subbarao-Warren with integer subcriticality (`H3`), while eliminating the
low-range cutoff directly in `main` into `max 3 A`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3_H1_R2

open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let Q := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (∑ p ∈ P, (p + 1).factorization 2) + (∑ q ∈ Q, (1 + q ^ n.factorization q).factorization 2) =
      padicValNat 2 n + 1 ∧
    1 ≤ Q.card ∧ (∀ q ∈ Q, 2 ≤ n.factorization q) ∧
    (∀ q ∈ Q, 1 ≤ (1 + q ^ n.factorization q).factorization 2)

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 → p % 4 = 3 → 2 ≤ (p + 1).factorization 2) ∧
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 → p % 8 = 7 → 3 ≤ (p + 1).factorization 2) ∧
    (∀ q ∈ n.primeFactors.erase 2, q % 4 = 1 → (1 + q ^ n.factorization q).factorization 2 = 1) ∧
    (∀ q ∈ n.primeFactors.erase 2, Even (n.factorization q) → (1 + q ^ n.factorization q).factorization 2 = 1)

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let Q := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (P.filter (fun p => p % 8 = 7)).card + (P.filter (fun p => p % 4 = 3)).card +
      P.card + Q.card ≤ padicValNat 2 n + 1 ∧
    ∏ p ∈ P, (p + 1) < 2 * ∏ p ∈ P, p

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    (∀ d ∈ ({4, 6, 15, 16, 17, 10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38,
        39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82,
        83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133,
        134, 141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 17, 67, 83, 331, 661} : Finset ℕ), p ∣ n) →
    (11 ∣ n ∨ 23 ∣ n) → (11 ∣ n ∨ 31 ∣ n) → (11 ∣ n ∨ 47 ∣ n ∨ 53 ∣ n) →
    4 ≤ padicValNat 2 n →
    (∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (p + 1).factorization 2) +
      (∑ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), (1 + q ^ n.factorization q).factorization 2) = padicValNat 2 n + 1 →
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 → p % 8 = 7 → 3 ≤ (p + 1).factorization 2) →
    ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (p + 1) <
      2 * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3.H1 := by
  intro h1 h2 h3 h4
  obtain ⟨A, hA⟩ := h4
  refine ⟨max 3 A, fun n hn huniq he11 hd2 hpf h11a h11b h11c => ?_⟩
  by_cases hcut : padicValNat 2 n ≤ 3
  · exact hcut.trans (le_max_left 3 A)
  · have hge : 4 ≤ padicValNat 2 n := by omega
    have hnsq : ¬ Squarefree (n / 2 ^ padicValNat 2 n) := by
      intro hsf
      obtain ⟨hzp_, hz2ne_, hz2n_⟩ := (huniq 3).mpr rfl
      have hcop : Nat.Coprime (3 ^ 2) (2 ^ padicValNat 2 n) :=
        ((Nat.coprime_primes hzp_ Nat.prime_two).mpr hz2ne_).pow _ _
      have hzd : 3 * 3 ∣ n / 2 ^ padicValNat 2 n := by
        rw [← sq]
        exact hcop.dvd_of_dvd_mul_left (by rw [Nat.mul_div_cancel' pow_padicValNat_dvd]; exact hz2n_)
      exact hzp_.not_isUnit (hsf 3 hzd)
    obtain ⟨hv2split, _, _, _⟩ := h1 n hn hnsq
    obtain ⟨_, hv2_8, _, _⟩ := h2 n hn
    obtain ⟨_, hsubc⟩ := h3 n hn hnsq
    exact (hA n hn huniq he11 hd2 hpf h11a h11b h11c hge hv2split hv2_8 hsubc).trans (le_max_right 3 A)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3_H1_R2
