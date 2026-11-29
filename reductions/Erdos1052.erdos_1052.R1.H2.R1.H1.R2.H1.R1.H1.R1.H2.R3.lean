import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H1.R1.H2.R3

Substantive 4-hypothesis reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H1.R1.H2` combining prime-propagation closure (`H1`), multiplicative-order prime lower bound `2^(v2(a)+1) + 1 <= q` (`H2`), and odd-prime cardinality with cross-divisibility (`H3`), while eliminating the
low-range cutoff directly in `main` into `max 3 K`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R3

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
  ∃ K : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    let f := fun q : ℕ => 1 + q ^ n.factorization q
    let d := ∑ q ∈ n.primeFactors, ∏ t ∈ n.primeFactors.erase q, f t
    4 ≤ ((n.gcd d).primeFactors.filter (fun p => p ∈ S ∧ 2 ≤ ((n.primeFactors.erase p).filter (fun q => p ∣ f q)).card)).card →
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r ∈ n.primeFactors.erase 2) →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      2 ^ (padicValNat 2 (padicValNat 2 n) + 1) + 1 ≤ q) →
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 →
    ((n.gcd d).primeFactors.filter (fun p => p ∈ S ∧ 2 ≤ ((n.primeFactors.erase p).filter (fun q => p ∣ f q)).card)).card ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  obtain ⟨K, hK⟩ := h4
  refine ⟨max 3 K, fun n hn hnsq S hS hns => ?_⟩
  dsimp only
  let f := fun q : ℕ => 1 + q ^ n.factorization q
  let d := ∑ q ∈ n.primeFactors, ∏ t ∈ n.primeFactors.erase q, f t
  by_cases hcut : ((n.gcd d).primeFactors.filter (fun p => p ∈ S ∧ 2 ≤ ((n.primeFactors.erase p).filter (fun q => p ∣ f q)).card)).card ≤ 3
  · exact hcut.trans (le_max_left 3 K)
  · have hge : 4 ≤ ((n.gcd d).primeFactors.filter (fun p => p ∈ S ∧ 2 ≤ ((n.primeFactors.erase p).filter (fun q => p ∣ f q)).card)).card := by omega
    obtain ⟨_, hclP, _⟩ := h1 n hn
    obtain ⟨_, _, hord⟩ := h2 n hn
    obtain ⟨_, hcard_le, _, _⟩ := h3 n hn hnsq
    exact (hK n hn hnsq S hS hns hge hclP (fun q hq hqd => (hord q hq hqd).2) hcard_le).trans (le_max_right 3 K)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R3
