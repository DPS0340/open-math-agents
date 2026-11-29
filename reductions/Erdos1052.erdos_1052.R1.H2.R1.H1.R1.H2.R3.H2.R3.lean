import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H2.R3

Substantive 4-hypothesis reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H2` combining prime-propagation closure (`H1`), multiplicative-order prime lower bound `2^(v2(a)+1) + 1 <= q` (`H2`), and odd-prime cardinality with cross-divisibility (`H3`), while eliminating the
low-range cutoff directly in `main` into `max 4 C`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R3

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
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let Q := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (n.primeFactors.erase 2).card = P.card + Q.card ∧
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 ∧
    1 ≤ Q.card ∧
    (∀ q ∈ Q, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ Q.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p)))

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
    5 ≤ ∑ p ∈ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))).filter (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2), (p + 1).factorization 2 →
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r ∈ n.primeFactors.erase 2) →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      2 ^ (padicValNat 2 (padicValNat 2 n) + 1) + 1 ≤ q) →
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 →
    ∑ p ∈ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))).filter (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2), (p + 1).factorization 2 ≤ C

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3.H2 := by
  intro h1 h2 h3 h4
  obtain ⟨C, hC⟩ := h4
  refine ⟨max 4 C, fun n hn z hzp hz5 hz2100 huniq hz3 hz5c hz7c => ?_⟩
  by_cases hcut : ∑ p ∈ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))).filter (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2), (p + 1).factorization 2 ≤ 4
  · exact hcut.trans (le_max_left 4 C)
  · have hge : 5 ≤ ∑ p ∈ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))).filter (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2), (p + 1).factorization 2 := by omega
    have hnsq : ¬ Squarefree (n / 2 ^ padicValNat 2 n) := by
      intro hsf
      have hz2n : z ^ 2 ∣ n := ((huniq z).mpr rfl).2.2
      have hcop : Nat.Coprime (z ^ 2) (2 ^ padicValNat 2 n) :=
        ((Nat.coprime_primes hzp Nat.prime_two).mpr (by omega : z ≠ 2)).pow _ _
      have hzd : z * z ∣ n / 2 ^ padicValNat 2 n := by
        rw [← sq]
        exact hcop.dvd_of_dvd_mul_left (by rw [Nat.mul_div_cancel' pow_padicValNat_dvd]; exact hz2n)
      exact (hzp).not_isUnit (hsf z hzd)
    obtain ⟨_, hclP, _⟩ := h1 n hn
    obtain ⟨_, _, hord⟩ := h2 n hn
    obtain ⟨_, hcard_le, _, _⟩ := h3 n hn hnsq
    exact (hC n hn z hzp hz5 hz2100 huniq hz3 hz5c hz7c hge hclP (fun q hq hqd => (hord q hq hqd).2) hcard_le).trans (le_max_right 4 C)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R3
