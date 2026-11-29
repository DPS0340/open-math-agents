import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H2.R2.H1.R1.H1.R1

Substantive 4-hypothesis reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H2.R2.H1.R1.H1` combining odd-part seed decomposition (`H1`), QR trichotomy across `a mod 4` (`H2`), and the rational abundancy pinch (`H3`), while eliminating
`(n.primeFactors.filter (fun p => p%3=1 ∧ (∃ j : ℕ, p+1=2^j) ∧
      ¬ ∃ y ∈ n.primeFactors, y%3=1 ∧ ∃ j : ℕ, 3≤j ∧ y+1=2^j*p)).card ≤ 2` directly in `main` into `max 2 M`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1_H1_R1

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
  ∀ E : ℕ,
    ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) → n.factorization 3 ≤ E →
    3 ≤ (n.primeFactors.filter (fun p => p%3=1 ∧ (∃ j : ℕ, p+1=2^j) ∧
      ¬ ∃ y ∈ n.primeFactors, y%3=1 ∧ ∃ j : ℕ, 3≤j ∧ y+1=2^j*p)).card →
    Odd (n / 2 ^ padicValNat 2 n) →
    (Odd (padicValNat 2 n) → 3 ∈ n.primeFactors.erase 2) →
    (4 / 3 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    (n.primeFactors.filter (fun p => p%3=1 ∧ (∃ j : ℕ, p+1=2^j) ∧
      ¬ ∃ y ∈ n.primeFactors, y%3=1 ∧ ∃ j : ℕ, 3≤j ∧ y+1=2^j*p)).card ≤ M

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1.H1 := by
  intro _ed_h1 _ed_h2 _ed_h3 _ed_h4 E
  obtain ⟨M, _ed_hA⟩ := _ed_h4 E
  refine ⟨max 2 M, fun n _ed_hn _ih0 _ih1 _ih2 _ih3 => ?_⟩
  by_cases _ed_hcut : (n.primeFactors.filter (fun p => p%3=1 ∧ (∃ j : ℕ, p+1=2^j) ∧
      ¬ ∃ y ∈ n.primeFactors, y%3=1 ∧ ∃ j : ℕ, 3≤j ∧ y+1=2^j*p)).card ≤ 2
  · exact _ed_hcut.trans (le_max_left 2 M)
  · have _ed_hge : 3 ≤ (n.primeFactors.filter (fun p => p%3=1 ∧ (∃ j : ℕ, p+1=2^j) ∧
      ¬ ∃ y ∈ n.primeFactors, y%3=1 ∧ ∃ j : ℕ, 3≤j ∧ y+1=2^j*p)).card := by omega
    obtain ⟨_ed_ha1, _, _ed_hodd, _, _⟩ := _ed_h1 n _ed_hn
    obtain ⟨_ed_hqr1, _, _⟩ := _ed_h2 n _ed_hn _ed_ha1
    obtain ⟨_, _, _, _ed_h43, _⟩ := _ed_h3 n _ed_hn _ed_ha1
    exact (_ed_hA n _ed_hn _ih0 _ih1 _ih2 _ih3 _ed_hge _ed_hodd (fun _ed_h => (_ed_hqr1 _ed_h).1) _ed_h43).trans (le_max_right 2 M)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1_H1_R1
