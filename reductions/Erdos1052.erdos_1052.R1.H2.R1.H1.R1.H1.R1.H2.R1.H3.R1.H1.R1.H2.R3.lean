import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2.R3

Substantive 4-hypothesis reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2` combining prime-propagation closure (`H1`), multiplicative-order prime lower bound `2^(v2(a)+1) + 1 <= q` (`H2`), and odd-prime cardinality with cross-divisibility (`H3`), while eliminating
`padicValNat 2 n ≤ 4` directly in `main` into `max 4 A`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R3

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
    n.factorization 3 = 19 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 4, 269, 292, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 13) →
    padicValNat 2 n % 3 ≠ 0 →
    (∀ d ∈ (({433, 439, 461, 467, 479, 499, 557, 587, 631, 641, 647, 659, 661, 677, 683, 727, 743, 751, 787, 809, 821, 823, 859, 881, 883} : Finset ℕ) ∪
      ({887, 919, 929, 937, 941, 971, 977, 991, 997, 1009, 1013, 1021, 1049, 1093, 1097, 1151, 1171, 1181, 1193, 1223, 1237, 1249, 1277, 1279, 1283} : Finset ℕ) ∪
      ({1289, 1307, 1319, 1327, 1361, 1367, 1399, 1427, 1439, 1451, 1481, 1487, 1493, 1499, 1567, 1571, 1579, 1609, 1613, 1621, 1627, 1721, 1733, 1789, 1871} : Finset ℕ) ∪
      ({1949, 1973, 2017, 2027, 2029, 2069, 2081, 2099, 2153, 2221, 2239, 2243, 2269, 2273, 2293, 2333, 2341, 2347, 2357, 2383, 2399, 2441, 2447, 2477, 2503} : Finset ℕ) ∪
      ({2543, 2549, 2579, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2741, 2753, 2819, 2851, 2903, 2939, 2953, 2957, 3037, 3061, 3067, 3089, 3121, 3137} : Finset ℕ) ∪
      ({3167, 3209, 3217, 3221, 3253, 3307, 3323, 3329, 3331, 3347, 3371, 3373, 3389, 3413, 3449, 3491, 3511, 3581, 3583, 3593, 3631, 3643, 3659, 3673, 3691} : Finset ℕ) ∪
      ({3709, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3919, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4139, 4157, 4177} : Finset ℕ) ∪
      ({4259, 4327} : Finset ℕ)),
      padicValNat 2 n % (2 * d) ≠ d) →
    5 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 → p + 1 ∣ 2 * n) →
    (∃ q ∈ n.primeFactors.erase 2, q ∣ 2 ^ padicValNat 2 n + 1) →
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro _ed_h1 _ed_h2 _ed_h3 _ed_h4
  obtain ⟨A, _ed_hA⟩ := _ed_h4
  refine ⟨max 4 A, fun n _ed_hn _ih0 _ih1 _ih2 _ih3 _ih4 _ih5 _ih6 _ih7 => ?_⟩
  by_cases _ed_hcut : padicValNat 2 n ≤ 4
  · exact _ed_hcut.trans (le_max_left 4 A)
  · have _ed_hge : 5 ≤ padicValNat 2 n := by omega
    obtain ⟨_ed_hp1d, _, _⟩ := _ed_h1 n _ed_hn
    obtain ⟨_, _ed_hqex, _⟩ := _ed_h2 n _ed_hn
    obtain ⟨_, _ed_hcard, _⟩ := _ed_h3 n _ed_hn
    exact (_ed_hA n _ed_hn _ih0 _ih1 _ih2 _ih3 _ih4 _ih5 _ih6 _ih7 _ed_hge _ed_hp1d _ed_hqex _ed_hcard).trans (le_max_right 4 A)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R3
