import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H2.R2.H1.R1.H1.R3

Substantive 4-hypothesis reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H2.R2.H1.R1.H1` combining prime-propagation closure (`H1`), multiplicative-order prime lower bound `2^(v2(a)+1) + 1 <= q` (`H2`), and odd-prime cardinality with cross-divisibility (`H3`), while eliminating
`(n.primeFactors.filter (fun p => p%3=1 ∧ (∃ j : ℕ, p+1=2^j) ∧
      ¬ ∃ y ∈ n.primeFactors, y%3=1 ∧ ∃ j : ℕ, 3≤j ∧ y+1=2^j*p)).card ≤ 4` directly in `main` into `max 4 M`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1_H1_R3

open scoped BigOperators Classical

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
  ∀ E : ℕ,
    ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) → n.factorization 3 ≤ E →
    5 ≤ (n.primeFactors.filter (fun p => p%3=1 ∧ (∃ j : ℕ, p+1=2^j) ∧
      ¬ ∃ y ∈ n.primeFactors, y%3=1 ∧ ∃ j : ℕ, 3≤j ∧ y+1=2^j*p)).card →
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 → p + 1 ∣ 2 * n) →
    (∃ q ∈ n.primeFactors.erase 2, q ∣ 2 ^ padicValNat 2 n + 1) →
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 →
    (n.primeFactors.filter (fun p => p%3=1 ∧ (∃ j : ℕ, p+1=2^j) ∧
      ¬ ∃ y ∈ n.primeFactors, y%3=1 ∧ ∃ j : ℕ, 3≤j ∧ y+1=2^j*p)).card ≤ M

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1.H1 := by
  intro _ed_h1 _ed_h2 _ed_h3 _ed_h4 E
  obtain ⟨M, _ed_hA⟩ := _ed_h4 E
  refine ⟨max 4 M, fun n _ed_hn _ih0 _ih1 _ih2 _ih3 => ?_⟩
  by_cases _ed_hcut : (n.primeFactors.filter (fun p => p%3=1 ∧ (∃ j : ℕ, p+1=2^j) ∧
      ¬ ∃ y ∈ n.primeFactors, y%3=1 ∧ ∃ j : ℕ, 3≤j ∧ y+1=2^j*p)).card ≤ 4
  · exact _ed_hcut.trans (le_max_left 4 M)
  · have _ed_hge : 5 ≤ (n.primeFactors.filter (fun p => p%3=1 ∧ (∃ j : ℕ, p+1=2^j) ∧
      ¬ ∃ y ∈ n.primeFactors, y%3=1 ∧ ∃ j : ℕ, 3≤j ∧ y+1=2^j*p)).card := by omega
    obtain ⟨_ed_hp1d, _, _⟩ := _ed_h1 n _ed_hn
    obtain ⟨_, _ed_hqex, _⟩ := _ed_h2 n _ed_hn
    obtain ⟨_, _ed_hcard, _⟩ := _ed_h3 n _ed_hn
    exact (_ed_hA n _ed_hn _ih0 _ih1 _ih2 _ih3 _ed_hge _ed_hp1d _ed_hqex _ed_hcard).trans (le_max_right 4 M)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1_H1_R3
