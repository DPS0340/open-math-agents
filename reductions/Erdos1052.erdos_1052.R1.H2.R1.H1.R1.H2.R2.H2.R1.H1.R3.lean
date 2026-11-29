import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H2.R1.H1.R3

Substantive 4-hypothesis reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H2.R1.H1` combining prime-propagation closure (`H1`), multiplicative-order prime lower bound `2^(v2(a)+1) + 1 <= q` (`H2`), and odd-prime cardinality with cross-divisibility (`H3`), while eliminating the
low-range cutoff directly in `main` into `max 4 A`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H1_R3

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
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let Q := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (n.primeFactors.erase 2).card = P.card + Q.card ∧
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 ∧
    1 ≤ Q.card ∧
    (∀ q ∈ Q, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ Q.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p)))

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    ((z = 5 ∧ n.factorization 5 % 4 = 2 ∧ (n.factorization 5 = 2 ∨ 41 ≤ n.factorization 5) ∧ 7 ∣ n ∧ 13 ∣ n) ∨
     (z = 5 ∧ n.factorization 5 % 8 = 4 ∧ (n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧ 79 ∣ n ∧ 157 ∣ n ∧ 313 ∣ n) ∨
     (z = 5 ∧ n.factorization 5 % 64 = 0 ∧ 41 ≤ n.factorization 5 ∧
       n.factorization 5 % 256 ≠ 128 ∧ n.factorization 5 % 1024 ≠ 512) ∨
     (z = 11 ∧ n.factorization 11 % 4 = 2 ∧ padicValNat 2 n % 4 = 2 ∧
       padicValNat 2 n % 20 ≠ 10 ∧ padicValNat 2 n % 28 ≠ 14 ∧
       3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 31 ∣ n ∧ 61 ∣ n) ∨
     (z = 181 ∧ n.factorization 181 % 4 = 2 ∧ padicValNat 2 n % 4 = 2 ∧
       padicValNat 2 n % 20 ≠ 10 ∧ padicValNat 2 n % 28 ≠ 14 ∧
       3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 8191 ∣ n ∧ 16381 ∣ n)) →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization z = d * w →
      Nat.Coprime w (1 + z ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ (b * (1 + z ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r p)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q * q ∣ b * (1 + z ^ d) * ∏ p ∈ F, (p + 1)) →
    5 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 → p + 1 ∣ 2 * n) →
    (∃ q ∈ n.primeFactors.erase 2, q ∣ 2 ^ padicValNat 2 n + 1) →
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 h3 h4
  obtain ⟨A, hA⟩ := h4
  refine ⟨max 4 A, fun n hn z hzp huniq hcases hcert => ?_⟩
  by_cases hcut : padicValNat 2 n ≤ 4
  · exact hcut.trans (le_max_left 4 A)
  · have hge : 5 ≤ padicValNat 2 n := by omega
    have hnsq : ¬ Squarefree (n / 2 ^ padicValNat 2 n) := by
      intro hsf
      obtain ⟨hzp_, hz2ne_, hz2n_⟩ := (huniq z).mpr rfl
      have hcop : Nat.Coprime (z ^ 2) (2 ^ padicValNat 2 n) :=
        ((Nat.coprime_primes hzp_ Nat.prime_two).mpr hz2ne_).pow _ _
      have hzd : z * z ∣ n / 2 ^ padicValNat 2 n := by
        rw [← sq]
        exact hcop.dvd_of_dvd_mul_left (by rw [Nat.mul_div_cancel' pow_padicValNat_dvd]; exact hz2n_)
      exact hzp_.not_isUnit (hsf z hzd)
    obtain ⟨hp1d, _, _⟩ := h1 n hn
    obtain ⟨_, hqex, _⟩ := h2 n hn
    obtain ⟨_, hcard_le, _, _⟩ := h3 n hn hnsq
    exact (hA n hn z hzp huniq hcases hcert hge hp1d hqex hcard_le).trans (le_max_right 4 A)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H1_R3
