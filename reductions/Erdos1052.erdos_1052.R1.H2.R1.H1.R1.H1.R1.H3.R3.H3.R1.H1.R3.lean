import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3_H3_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R3.H3.R1.H1.R3

Substantive 4-hypothesis reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R3.H3.R1.H1` combining prime-propagation closure (`H1`), multiplicative-order prime lower bound `2^(v2(a)+1) + 1 <= q` (`H2`), and odd-prime cardinality with cross-divisibility (`H3`), while eliminating
`let P := (n.primeFactors.erase 2).filter (fun r => r≠3)
    (P.filter (fun q => (∃ p∈P,p∣q+1) ∧
      (4∣q+1 ∨ 3≤(q+1).primeFactors.card))).card ≤ 4` directly in `main` into `max 4 J`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3_H3_R1_H1_R3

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
  ∃ J : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    200 < n.factorization 3 →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37,
        38, 39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73,
        74, 76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116,
        118, 121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    35∣n →
    5 ≤ let P := (n.primeFactors.erase 2).filter (fun r => r≠3)
    (P.filter (fun q => (∃ p∈P,p∣q+1) ∧
      (4∣q+1 ∨ 3≤(q+1).primeFactors.card))).card →
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 → p + 1 ∣ 2 * n) →
    (∃ q ∈ n.primeFactors.erase 2, q ∣ 2 ^ padicValNat 2 n + 1) →
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 →
    let P := (n.primeFactors.erase 2).filter (fun r => r≠3)
    (P.filter (fun q => (∃ p∈P,p∣q+1) ∧
      (4∣q+1 ∨ 3≤(q+1).primeFactors.card))).card ≤ J

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3_H3_R1.H1 := by
  intro _ed_h1 _ed_h2 _ed_h3 _ed_h4
  obtain ⟨J, _ed_hA⟩ := _ed_h4
  refine ⟨max 4 J, fun n _ed_hn _ih0 _ih1 _ih2 _ih3 _ih4 => ?_⟩
  by_cases _ed_hcut : let P := (n.primeFactors.erase 2).filter (fun r => r≠3)
    (P.filter (fun q => (∃ p∈P,p∣q+1) ∧
      (4∣q+1 ∨ 3≤(q+1).primeFactors.card))).card ≤ 4
  · exact _ed_hcut.trans (le_max_left 4 J)
  · have _ed_hge : 5 ≤ let P := (n.primeFactors.erase 2).filter (fun r => r≠3)
    (P.filter (fun q => (∃ p∈P,p∣q+1) ∧
      (4∣q+1 ∨ 3≤(q+1).primeFactors.card))).card := by omega
    obtain ⟨_ed_hp1d, _, _⟩ := _ed_h1 n _ed_hn
    obtain ⟨_, _ed_hqex, _⟩ := _ed_h2 n _ed_hn
    obtain ⟨_, _ed_hcard, _⟩ := _ed_h3 n _ed_hn
    exact (_ed_hA n _ed_hn _ih0 _ih1 _ih2 _ih3 _ih4 _ed_hge _ed_hp1d _ed_hqex _ed_hcard).trans (le_max_right 4 J)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3_H3_R1_H1_R3
