import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R3.H1.R3

Substantive 4-hypothesis reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R3.H1` combining prime-propagation closure (`H1`), multiplicative-order prime lower bound `2^(v2(a)+1) + 1 <= q` (`H2`), and odd-prime cardinality with cross-divisibility (`H3`), while eliminating
`padicValNat 2 n ≤ 4` directly in `main` into `max 4 A`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R3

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
    n.factorization 3 = 13 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 4, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({9, 11, 13, 15, 17, 19, 21, 41, 73, 88, 89, 107, 113, 136, 137, 159, 173, 181, 200,
        213, 227, 232, 233, 237, 239, 241, 248, 263, 271, 283, 293, 296, 301, 305, 309, 311, 327,
        329, 331, 337, 344, 367, 373, 381, 395, 397} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    11 ∣ n → (23 ∣ n ∨ 31 ∣ n) → (∀ d ∈ (({3391,6011,288307,770047,781567} : Finset ℕ) ∪ {1327,1567,1987,2203,2347,2551,2851,1021,3307,3547,3583,3631,3691,1621,6163,2221,6991,7963,8167}), padicValNat 2 n % (2*d) ≠ d) →
    5 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 → p + 1 ∣ 2 * n) →
    (∃ q ∈ n.primeFactors.erase 2, q ∣ 2 ^ padicValNat 2 n + 1) →
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3.H1 := by
  intro h1 h2 h3 h4
  obtain ⟨A, hA⟩ := h4
  refine ⟨max 4 A, fun n hn x0 x1 x2 x3 x4 x5 x6 x7 => ?_⟩
  by_cases hcut : padicValNat 2 n ≤ 4
  · exact hcut.trans (le_max_left 4 A)
  · have hge : 5 ≤ padicValNat 2 n := by omega
    obtain ⟨hp1d, _, _⟩ := h1 n hn
    obtain ⟨_, hqex, _⟩ := h2 n hn
    obtain ⟨_, hcard_le, _⟩ := h3 n hn
    exact (hA n hn x0 x1 x2 x3 x4 x5 x6 x7 hge hp1d hqex hcard_le).trans (le_max_right 4 A)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R3
