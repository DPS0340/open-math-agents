import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H1.R1.H2.R2

Substantive 4-hypothesis reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H1.R1.H2` combining split 2-adic valuation accounting (`H1`), universal mod-4/mod-8 valuation laws (`H2`), and weighted mod-8 Subbarao-Warren with integer subcriticality (`H3`), while eliminating the
low-range cutoff directly in `main` into `max 2 K`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R2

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
  ∃ K : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    let f := fun q : ℕ => 1 + q ^ n.factorization q
    let d := ∑ q ∈ n.primeFactors, ∏ t ∈ n.primeFactors.erase q, f t
    3 ≤ ((n.gcd d).primeFactors.filter (fun p => p ∈ S ∧ 2 ≤ ((n.primeFactors.erase p).filter (fun q => p ∣ f q)).card)).card →
    (∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (p + 1).factorization 2) +
      (∑ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), (1 + q ^ n.factorization q).factorization 2) = padicValNat 2 n + 1 →
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 → p % 8 = 7 → 3 ≤ (p + 1).factorization 2) →
    ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (p + 1) <
      2 * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p →
    ((n.gcd d).primeFactors.filter (fun p => p ∈ S ∧ 2 ≤ ((n.primeFactors.erase p).filter (fun q => p ∣ f q)).card)).card ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  obtain ⟨K, hK⟩ := h4
  refine ⟨max 2 K, fun n hn hnsq S hS hns => ?_⟩
  dsimp only
  let f := fun q : ℕ => 1 + q ^ n.factorization q
  let d := ∑ q ∈ n.primeFactors, ∏ t ∈ n.primeFactors.erase q, f t
  by_cases hcut : ((n.gcd d).primeFactors.filter (fun p => p ∈ S ∧ 2 ≤ ((n.primeFactors.erase p).filter (fun q => p ∣ f q)).card)).card ≤ 2
  · exact hcut.trans (le_max_left 2 K)
  · have hge : 3 ≤ ((n.gcd d).primeFactors.filter (fun p => p ∈ S ∧ 2 ≤ ((n.primeFactors.erase p).filter (fun q => p ∣ f q)).card)).card := by omega
    obtain ⟨hv2split, _, _, _⟩ := h1 n hn hnsq
    obtain ⟨_, hv2_8, _, _⟩ := h2 n hn
    obtain ⟨_, hsubc⟩ := h3 n hn hnsq
    exact (hK n hn hnsq S hS hns hge hv2split hv2_8 hsubc).trans (le_max_right 2 K)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R2
