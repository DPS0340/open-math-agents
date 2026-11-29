import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H2.R1.H2.R2

Substantive 4-hypothesis reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H2.R1.H2` combining split 2-adic valuation accounting (`H1`), universal mod-4/mod-8 valuation laws (`H2`), and weighted mod-8 Subbarao-Warren with integer subcriticality (`H3`), while eliminating the
low-range cutoff directly in `main` into `max 3 A`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R2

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
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 11 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 8 = 0 →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → (¬ 13 ∣ n → z < 211) →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization z = d * w →
      Nat.Coprime w (1 + z ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ (b * (1 + z ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r p)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q * q ∣ b * (1 + z ^ d) * ∏ p ∈ F, (p + 1)) →
    4 ≤ padicValNat 2 n →
    (∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (p + 1).factorization 2) +
      (∑ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), (1 + q ^ n.factorization q).factorization 2) = padicValNat 2 n + 1 →
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 → p % 8 = 7 → 3 ≤ (p + 1).factorization 2) →
    ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (p + 1) <
      2 * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4
  obtain ⟨A, hA⟩ := h4
  refine ⟨max 3 A, fun n hn z hzp hz11 hz2100 huniq he8 hmod h20 h28 h3d h5d h7d h13d hcert => ?_⟩
  by_cases hcut : padicValNat 2 n ≤ 3
  · exact hcut.trans (le_max_left 3 A)
  · have hge : 4 ≤ padicValNat 2 n := by omega
    have hnsq : ¬ Squarefree (n / 2 ^ padicValNat 2 n) := by
      intro hsf
      obtain ⟨hzp_, hz2ne_, hz2n_⟩ := (huniq z).mpr rfl
      have hcop : Nat.Coprime (z ^ 2) (2 ^ padicValNat 2 n) :=
        ((Nat.coprime_primes hzp_ Nat.prime_two).mpr hz2ne_).pow _ _
      have hzd : z * z ∣ n / 2 ^ padicValNat 2 n := by
        rw [← sq]
        exact hcop.dvd_of_dvd_mul_left (by rw [Nat.mul_div_cancel' pow_padicValNat_dvd]; exact hz2n_)
      exact hzp_.not_isUnit (hsf z hzd)
    obtain ⟨hv2split, _, _, _⟩ := h1 n hn hnsq
    obtain ⟨_, hv2_8, _, _⟩ := h2 n hn
    obtain ⟨_, hsubc⟩ := h3 n hn hnsq
    exact (hA n hn z hzp hz11 hz2100 huniq he8 hmod h20 h28 h3d h5d h7d h13d hcert hge hv2split hv2_8 hsubc).trans (le_max_right 3 A)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R2
