import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R3

Substantive 4-hypothesis reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3` combining prime-propagation closure (`H1`), multiplicative-order prime lower bound `2^(v2(a)+1) + 1 <= q` (`H2`), and odd-prime cardinality with cross-divisibility (`H3`), while eliminating
`padicValNat 2 n ≤ 4` directly in `main` into `max 4 A`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R3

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
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    262 ≤ padicValNat 2 n → padicValNat 2 n % 16 = 8 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ((({296, 328, 344, 376, 536, 568, 632, 712, 776, 824, 856, 904, 1048, 1304, 1384, 1432, 1528, 1544, 1688, 1784, 1816, 1832, 1864, 1912, 2056} : Finset ℕ) ∪
      ({2104, 2168, 2216, 2536, 2648, 2824} : Finset ℕ)) ∪
      (({3064, 3176, 3272, 3352, 3544, 3592, 3704, 3832, 3896, 4024, 4184, 4376, 4568, 4856, 4904, 5128, 5384, 5608, 5752, 6008, 6056, 6152, 6296, 6568, 6616} : Finset ℕ) ∪
      ({6856, 7016, 7048, 7096, 7256, 7528, 7768, 8104, 8728, 9208, 9304, 9544, 9704, 9784, 9832, 9896, 10264, 10312, 10424, 10552, 10568, 11416, 11624, 11768, 11864} : Finset ℕ) ∪
      ({11992, 12088, 12424, 12472, 12536, 12568, 12664, 12968, 13016, 13256, 13336, 13544, 13768, 13864, 13928, 14072, 14216, 14296, 14312, 14648, 14968, 14984, 15032, 15256, 15304} : Finset ℕ) ∪
      ({15464, 15608, 15944} : Finset ℕ))),
      padicValNat 2 n % (2 * d) ≠ d) →
    5 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 → p + 1 ∣ 2 * n) →
    (∃ q ∈ n.primeFactors.erase 2, q ∣ 2 ^ padicValNat 2 n + 1) →
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro _ed_h1 _ed_h2 _ed_h3 _ed_h4
  obtain ⟨A, _ed_hA⟩ := _ed_h4
  refine ⟨max 4 A, fun n _ed_hn _ih0 _ih1 _ih2 _ih3 _ih4 _ih5 => ?_⟩
  by_cases _ed_hcut : padicValNat 2 n ≤ 4
  · exact _ed_hcut.trans (le_max_left 4 A)
  · have _ed_hge : 5 ≤ padicValNat 2 n := by omega
    obtain ⟨_ed_hp1d, _, _⟩ := _ed_h1 n _ed_hn
    obtain ⟨_, _ed_hqex, _⟩ := _ed_h2 n _ed_hn
    obtain ⟨_, _ed_hcard, _⟩ := _ed_h3 n _ed_hn
    exact (_ed_hA n _ed_hn _ih0 _ih1 _ih2 _ih3 _ih4 _ih5 _ed_hge _ed_hp1d _ed_hqex _ed_hcard).trans (le_max_right 4 A)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R3
