import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R2

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H2.R2.H2.R2

Substantive 4-hypothesis reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H2.R2.H2` combining split 2-adic valuation accounting (`H1`), universal mod-4/mod-8 valuation laws (`H2`), and weighted mod-8 Subbarao-Warren with integer subcriticality (`H3`), while eliminating the
low-range cutoff directly in `main` into `max 3 C`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R2_H2_R2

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
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
        n.factorization 5 % (2 * d) ≠ d) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
    let w := fun p : ℕ => (p + 1).factorization 2
    let S := P.filter fun p => p + 1 ≠ 2 ^ w p
    let good := fun p : ℕ => p % 3 = 1 ∧ ∀ q ∈ (ordCompl[z] (ordCompl[2] (p + 1))).primeFactors, q % 3 = 1
    let supplied := fun p : ℕ => (¬ p ∣ 1 + z ^ (n.factorization z)) ∧ ((w p = 2 ∧ p ∣ 2 ^ (n.factorization 2) + 1) ∨ ∃ q ∈ P, p < q ∧ p ∣ q + 1)
    4 ≤ (S.filter (fun p => good p ∧ Even (w p) ∧ z % 3 = 2 ∧ Odd ((p + 1).factorization z) ∧ supplied p)).sum w →
    1 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card →
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 → p % 8 = 7 → 3 ≤ (p + 1).factorization 2) →
    ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (p + 1) <
      2 * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p →
    (S.filter (fun p => good p ∧ Even (w p) ∧ z % 3 = 2 ∧ Odd ((p + 1).factorization z) ∧ supplied p)).sum w ≤ C

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R2.H2 := by
  intro h1 h2 h3 h4
  obtain ⟨C, hC⟩ := h4
  refine ⟨max 3 C, fun n hn z hzp hz5 hz2100 huniq hz3 hz5c hz7c => ?_⟩
  dsimp only
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  let w := fun p : ℕ => (p + 1).factorization 2
  let S := P.filter fun p => p + 1 ≠ 2 ^ w p
  let good := fun p : ℕ => p % 3 = 1 ∧ ∀ q ∈ (ordCompl[z] (ordCompl[2] (p + 1))).primeFactors, q % 3 = 1
  let supplied := fun p : ℕ => (¬ p ∣ 1 + z ^ (n.factorization z)) ∧ ((w p = 2 ∧ p ∣ 2 ^ (n.factorization 2) + 1) ∨ ∃ q ∈ P, p < q ∧ p ∣ q + 1)
  by_cases hcut : (S.filter (fun p => good p ∧ Even (w p) ∧ z % 3 = 2 ∧ Odd ((p + 1).factorization z) ∧ supplied p)).sum w ≤ 3
  · exact hcut.trans (le_max_left 3 C)
  · have hge : 4 ≤ (S.filter (fun p => good p ∧ Even (w p) ∧ z % 3 = 2 ∧ Odd ((p + 1).factorization z) ∧ supplied p)).sum w := by omega
    have hnsq : ¬ Squarefree (n / 2 ^ padicValNat 2 n) := by
      intro hsf
      obtain ⟨hzp_, hz2ne_, hz2n_⟩ := (huniq z).mpr rfl
      have hcop : Nat.Coprime (z ^ 2) (2 ^ padicValNat 2 n) :=
        ((Nat.coprime_primes hzp_ Nat.prime_two).mpr hz2ne_).pow _ _
      have hzd : z * z ∣ n / 2 ^ padicValNat 2 n := by
        rw [← sq]
        exact hcop.dvd_of_dvd_mul_left (by rw [Nat.mul_div_cancel' pow_padicValNat_dvd]; exact hz2n_)
      exact hzp_.not_isUnit (hsf z hzd)
    obtain ⟨_, hQ1_, _, _⟩ := h1 n hn hnsq
    obtain ⟨_, hv2_8, _, _⟩ := h2 n hn
    obtain ⟨_, hsubc⟩ := h3 n hn hnsq
    exact (hC n hn z hzp hz5 hz2100 huniq hz3 hz5c hz7c hge hQ1_ hv2_8 hsubc).trans (le_max_right 3 C)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R2_H2_R2
