import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H2.R2.H1.R1.H1.R2

Substantive 4-hypothesis reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H2.R2.H1.R1.H1` combining split 2-adic valuation accounting (`H1`), universal mod-4/mod-8 valuation laws (`H2`), and weighted mod-8 Subbarao-Warren with integer subcriticality (`H3`), while eliminating
`(n.primeFactors.filter (fun p => p%3=1 ∧ (∃ j : ℕ, p+1=2^j) ∧
      ¬ ∃ y ∈ n.primeFactors, y%3=1 ∧ ∃ j : ℕ, 3≤j ∧ y+1=2^j*p)).card ≤ 3` directly in `main` into `max 3 M`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1_H1_R2

open scoped BigOperators Classical

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let Q := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (∑ p ∈ P, (p + 1).factorization 2) + (∑ q ∈ Q, (1 + q ^ n.factorization q).factorization 2) =
      padicValNat 2 n + 1 ∧
    (∀ q ∈ Q, 2 ≤ n.factorization q) ∧
    (∀ q ∈ Q, 1 ≤ (1 + q ^ n.factorization q).factorization 2)

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 → p % 4 = 3 → 2 ≤ (p + 1).factorization 2) ∧
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 → p % 8 = 7 → 3 ≤ (p + 1).factorization 2) ∧
    (∀ q ∈ n.primeFactors.erase 2, q % 4 = 1 → (1 + q ^ n.factorization q).factorization 2 = 1) ∧
    (∀ q ∈ n.primeFactors.erase 2, Even (n.factorization q) → (1 + q ^ n.factorization q).factorization 2 = 1)

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let Q := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (P.filter (fun p => p % 8 = 7)).card + (P.filter (fun p => p % 4 = 3)).card +
      P.card + Q.card ≤ padicValNat 2 n + 1 ∧
    ∏ p ∈ P, (p + 1) < 2 * ∏ p ∈ P, p

def H4 : Prop :=
  ∀ E : ℕ,
    ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) → n.factorization 3 ≤ E →
    4 ≤ (n.primeFactors.filter (fun p => p%3=1 ∧ (∃ j : ℕ, p+1=2^j) ∧
      ¬ ∃ y ∈ n.primeFactors, y%3=1 ∧ ∃ j : ℕ, 3≤j ∧ y+1=2^j*p)).card →
    (∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), 2 ≤ n.factorization q) →
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 → p % 8 = 7 → 3 ≤ (p + 1).factorization 2) →
    ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (p + 1) <
      2 * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p →
    (n.primeFactors.filter (fun p => p%3=1 ∧ (∃ j : ℕ, p+1=2^j) ∧
      ¬ ∃ y ∈ n.primeFactors, y%3=1 ∧ ∃ j : ℕ, 3≤j ∧ y+1=2^j*p)).card ≤ M

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1.H1 := by
  intro _ed_h1 _ed_h2 _ed_h3 _ed_h4 E
  obtain ⟨M, _ed_hA⟩ := _ed_h4 E
  refine ⟨max 3 M, fun n _ed_hn _ih0 _ih1 _ih2 _ih3 => ?_⟩
  by_cases _ed_hcut : (n.primeFactors.filter (fun p => p%3=1 ∧ (∃ j : ℕ, p+1=2^j) ∧
      ¬ ∃ y ∈ n.primeFactors, y%3=1 ∧ ∃ j : ℕ, 3≤j ∧ y+1=2^j*p)).card ≤ 3
  · exact _ed_hcut.trans (le_max_left 3 M)
  · have _ed_hge : 4 ≤ (n.primeFactors.filter (fun p => p%3=1 ∧ (∃ j : ℕ, p+1=2^j) ∧
      ¬ ∃ y ∈ n.primeFactors, y%3=1 ∧ ∃ j : ℕ, 3≤j ∧ y+1=2^j*p)).card := by omega
    obtain ⟨_, _ed_hQge2, _⟩ := _ed_h1 n _ed_hn
    obtain ⟨_, _ed_hv2_8, _, _⟩ := _ed_h2 n _ed_hn
    obtain ⟨_, _ed_hsubc⟩ := _ed_h3 n _ed_hn
    exact (_ed_hA n _ed_hn _ih0 _ih1 _ih2 _ih3 _ed_hge _ed_hQge2 _ed_hv2_8 _ed_hsubc).trans (le_max_right 3 M)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1_H1_R2
