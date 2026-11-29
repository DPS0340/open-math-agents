import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R2

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R2.H2.R3

Substantive 4-hypothesis reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R2.H2` combining prime-propagation closure (`H1`), multiplicative-order prime lower bound `2^(v2(a)+1) + 1 <= q` (`H2`), and odd-prime cardinality with cross-divisibility (`H3`), while eliminating
`padicValNat 2 n ≤ 4` directly in `main` into `max 4 A`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R3

open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 → p + 1 ∣ 2 * n) ∧
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r ∈ n.primeFactors.erase 2) ∧
    (∀ q ∈ n.primeFactors.erase 2,
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + q ^ n.factorization q → r ∈ n.primeFactors.erase 2)

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    1 ≤ padicValNat 2 n ∧
    (∃ q ∈ n.primeFactors.erase 2, q ∣ 2 ^ padicValNat 2 n + 1) ∧
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      2 ^ (padicValNat 2 (padicValNat 2 n) + 1) ∣ q - 1 ∧
      2 ^ (padicValNat 2 (padicValNat 2 n) + 1) + 1 ≤ q)

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let Q := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (n.primeFactors.erase 2).card = P.card + Q.card ∧
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 ∧
    (∀ q ∈ Q, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ Q.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p)))

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 11 ∨ n.factorization 3 = 13 ∨ n.factorization 3 = 19) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (n.factorization 3 = 11 → ∀ d ∈ ({4, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (n.factorization 3 = 13 → ∀ d ∈ ({2, 4, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (n.factorization 3 = 19 → ∀ d ∈ ({2, 8, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    Odd (padicValNat 2 n) →
    (∀ p : ℕ, p.Prime → p ∣ Nat.gcd (padicValNat 2 n) (2^(padicValNat 2 n)+1) → p = 3) →
    padicValNat 3 (padicValNat 2 n) + (((padicValNat 2 n) : ℕ).primeFactorsList.filter (fun p => p % 3 == 2)).length ≤
      (if n.factorization 3 = 11 then 7 else if n.factorization 3 = 13 then 8 else 13) →
    5 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 → p + 1 ∣ 2 * n) →
    (∃ q ∈ n.primeFactors.erase 2, q ∣ 2 ^ padicValNat 2 n + 1) →
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R2.H2 := by
  intro h1 h2 h3 h4
  obtain ⟨A, hA⟩ := h4
  refine ⟨max 4 A, fun n hn x0 x1 x2 x3 x4 x5 x6 x7 x8 => ?_⟩
  by_cases hcut : padicValNat 2 n ≤ 4
  · exact hcut.trans (le_max_left 4 A)
  · have hge : 5 ≤ padicValNat 2 n := by omega
    obtain ⟨hp1d, _, _⟩ := h1 n hn
    obtain ⟨_, hqex, _⟩ := h2 n hn
    obtain ⟨_, hcard_le, _⟩ := h3 n hn
    exact (hA n hn x0 x1 x2 x3 x4 x5 x6 x7 x8 hge hp1d hqex hcard_le).trans (le_max_right 4 A)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R3
