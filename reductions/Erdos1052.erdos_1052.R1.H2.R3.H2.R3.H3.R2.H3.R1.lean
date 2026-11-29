import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3_H3_R2

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R3.H3.R2.H3.R1

Substantive 4-hypothesis reduction of `Erdos1052.erdos_1052.R1.H2.R3.H2.R3.H3.R2.H3` combining odd-part seed decomposition (`H1`), QR trichotomy across `a mod 4` (`H2`), and the rational abundancy pinch (`H3`), while eliminating
`(n.primeFactors.erase 2).card ≤ 2` directly in `main` into `max 2 K`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3_H3_R2_H3_R1

open scoped BigOperators Classical

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    1 ≤ padicValNat 2 n ∧
    n = 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) ∧
    Odd (n / 2 ^ padicValNat 2 n) ∧
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ padicValNat 2 n →
    (Odd (padicValNat 2 n) →
      3 ∈ n.primeFactors.erase 2 ∧
      ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) ∧
    (padicValNat 2 n % 4 = 2 →
      5 ∈ n.primeFactors.erase 2 ∧
      ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) ∧
    (4 ∣ padicValNat 2 n →
      ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 ∧ ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 ∧
      ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1)

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ padicValNat 2 n →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let Q := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    Disjoint P Q ∧ P ∪ Q = n.primeFactors.erase 2 ∧
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 ∧
    (4 / 3 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) ∧
    ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) < 2

def H4 : Prop :=
  (∀ p e : ℕ,
    (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)) →
  (∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3) →
    ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    1 ≤ padicValNat 2 n →
  (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
  (1 + 2 ^ padicValNat 2 n) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
  2 ^ (padicValNat 2 n + 1) * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p →
  1 + 2 ^ padicValNat 2 n ∣ ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p →
  (∀ q : ℕ, q.Prime → q ∣ 1 + 2 ^ padicValNat 2 n → q ∈ n.primeFactors.erase 2) →
  (∀ p ∈ n.primeFactors.erase 2,
  1 + p ^ n.factorization p ∣
  2 ^ (padicValNat 2 n + 1) * ∏ q ∈ (n.primeFactors.erase 2).erase p, q ^ n.factorization q) →
    3 ≤ (n.primeFactors.erase 2).card →
    Odd (n / 2 ^ padicValNat 2 n) →
    (Odd (padicValNat 2 n) → 3 ∈ n.primeFactors.erase 2) →
    (4 / 3 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    (n.primeFactors.erase 2).card ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3_H3_R2.H3 := by
  intro _ed_h1 _ed_h2 _ed_h3 _ed_h4 _oh0 _oh1
  obtain ⟨K, _ed_hA⟩ := _ed_h4 _oh0 _oh1
  refine ⟨max 2 K, fun n _ed_hn _ih0 _ih1 _ih2 _ih3 _ih4 _ih5 => ?_⟩
  by_cases _ed_hcut : (n.primeFactors.erase 2).card ≤ 2
  · exact _ed_hcut.trans (le_max_left 2 K)
  · have _ed_hge : 3 ≤ (n.primeFactors.erase 2).card := Nat.lt_of_not_ge _ed_hcut
    obtain ⟨_ed_ha1, _, _ed_hodd, _, _⟩ := _ed_h1 n _ed_hn
    obtain ⟨_ed_hqr1, _, _⟩ := _ed_h2 n _ed_hn _ed_ha1
    obtain ⟨_, _, _, _ed_h43, _⟩ := _ed_h3 n _ed_hn _ed_ha1
    exact (_ed_hA n _ed_hn _ih0 _ih1 _ih2 _ih3 _ih4 _ih5 _ed_hge _ed_hodd (fun _ed_h => (_ed_hqr1 _ed_h).1) _ed_h43).trans (le_max_right 2 K)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3_H3_R2_H3_R1
