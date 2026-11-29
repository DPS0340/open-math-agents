import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2

/-!
# Admissible sieve (`2100 ≤ z`, `a % 64 ≠ 32`) and CRT parent elimination in H2.R1.H1.R2.H2

Reduction of `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H2` (the simple-parent branch with unique
simple parents `q % 42 = 13` for `7` and `p % 114 = 37` for `19`):
1. Admissibility forces `∀ z ∈ S, 2100 ≤ z`, which together with `p % 3 = 1` for simple primes
   `≠ 2, 3, 5` excludes every prime `r < 2100` with `r % 3 = 2` (`r ≠ 2, 5`), including `11` and `641`.
2. Excluding `641 ∣ n` unconditionally proves `padicValNat 2 n % 64 ≠ 32`.
3. Combining `¬ 5 ∣ 1 + q` (collision with `5 ∣ 1 + 19`), `¬ 49 ∣ 1 + q` (simple `7`), `¬ 13 ∣ n`,
   and `¬ 11 ∣ n` eliminates every candidate `q % 42 = 13` below `433` except `q = 223`
   (ruling out `55, 97, 139, 181, 265, 307, 349, 391`), proving `q = 223 ∨ 433 ≤ q`.
4. Similarly, `¬ 5 ∣ 1 + p` and compositeness eliminate `265, 379, 493` among `p % 114 = 37`,
   proving `p = 37 ∨ p = 151 ∨ 607 ≤ p`.

Splitting 4-way on `(q = 223 vs 433 ≤ q)` × `(p = 37 ∨ p = 151 vs 607 ≤ p)` yields `H1..H4`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1

open scoped Classical

/-- Smallest surviving parents: `q = 223` (`223 ∣ n`) and `p ∈ {37, 151}`, with `2100 ≤ z` and
`padicValNat 2 n % 64 ≠ 32`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    223 ∣ n → n.factorization 223 = 1 → (37 ∣ n ∨ 151 ∣ n) →
    padicValNat 2 n ≤ A

/-- `q = 223` (`223 ∣ n`) with large `19`-parent `607 ≤ p` (`p % 114 = 37`, `¬ 5 ∣ 1 + p`). -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    223 ∣ n → n.factorization 223 = 1 →
    (∃ p ∈ n.primeFactors, p ∉ S ∧ n.factorization p = 1 ∧ 607 ≤ p ∧ p % 114 = 37 ∧
      19 ∣ 1 + p ∧ ¬ 5 ∣ 1 + p ∧ ∀ r ∈ n.primeFactors.erase p, ¬ 19 ∣ 1 + r ^ n.factorization r) →
    padicValNat 2 n ≤ A

/-- Large `7`-parent `433 ≤ q` (`q % 42 = 13`, `¬ 5 ∣ 1 + q`, `¬ 49 ∣ 1 + q`) with
`p ∈ {37, 151}`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ 433 ≤ q ∧ q % 42 = 13 ∧
      7 ∣ 1 + q ∧ ¬ 5 ∣ 1 + q ∧ ¬ 49 ∣ 1 + q ∧
      ∀ r ∈ n.primeFactors.erase q, ¬ 7 ∣ 1 + r ^ n.factorization r) →
    (37 ∣ n ∨ 151 ∣ n) →
    padicValNat 2 n ≤ A

/-- Both parents large: `433 ≤ q` (`q % 42 = 13`) and `607 ≤ p` (`p % 114 = 37`). -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ 433 ≤ q ∧ q % 42 = 13 ∧
      7 ∣ 1 + q ∧ ¬ 5 ∣ 1 + q ∧ ¬ 49 ∣ 1 + q ∧
      ∀ r ∈ n.primeFactors.erase q, ¬ 7 ∣ 1 + r ^ n.factorization r) →
    (∃ p ∈ n.primeFactors, p ∉ S ∧ n.factorization p = 1 ∧ 607 ≤ p ∧ p % 114 = 37 ∧
      19 ∣ 1 + p ∧ ¬ 5 ∣ 1 + p ∧ ∀ r ∈ n.primeFactors.erase p, ¬ 19 ∣ 1 + r ^ n.factorization r) →
    padicValNat 2 n ≤ A

lemma mem_S_ge_2100 {S : Finset ℕ}
    (hSz : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hSprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    ∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z := by
  intro z hz
  refine ⟨?_, (hSz z hz).2⟩
  have hge1 : ∀ w ∈ S, (1 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) := by
    intro w hw
    have hden : (0 : ℚ) < (w : ℚ) - 2 - (S.card : ℚ) := by
      have : (S.card : ℚ) + 3 ≤ (w : ℚ) := by exact_mod_cast (hSz w hw).2
      linarith
    rw [one_le_div hden]
    have : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
    linarith
  have hsingle : ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) ≤ 2101 / 2097 := by
    refine le_trans ?_ hSprod
    rw [← Finset.mul_prod_erase S _ hz]
    exact le_mul_of_one_le_right (by linarith [hge1 z hz])
      (Finset.one_le_prod fun w hw => hge1 w (Finset.mem_of_mem_erase hw))
  have hcard1 : (1 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast Finset.one_le_card.mpr ⟨z, hz⟩
  have hdenz : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ) := by
    have : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast (hSz z hz).2
    linarith
  have hden3 : (0 : ℚ) < (z : ℚ) - 3 := by linarith
  have hbound : ((z : ℚ) + 1) / ((z : ℚ) - 3) ≤ 2101 / 2097 :=
    le_trans (div_le_div_of_nonneg_left (by positivity) hdenz (by linarith)) hsingle
  have hmul : ((z : ℚ) + 1) * 2097 ≤ 2101 * ((z : ℚ) - 3) :=
    (div_le_div_iff₀ hden3 (by norm_num : (0 : ℚ) < 2097)).mp hbound
  have hz_rat : (2100 : ℚ) ≤ (z : ℚ) := by linarith
  exact_mod_cast hz_rat

lemma not_dvd_of_lt_2100_mod3_eq2 {n r : ℕ} {S : Finset ℕ} (hpos : 0 < n)
    (hSz2 : ∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z)
    (honly5 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr5 : r ≠ 5) (hrlt : r < 2100) (hrmod : r % 3 = 2) :
    ¬ r ∣ n := by
  intro hrd
  have hr3 : r ≠ 3 := by omega
  have hrnotS : r ∉ S := fun hm => by have := (hSz2 r hm).1; omega
  have hrmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrd, hpos.ne'⟩
  have hmod1 := honly5 r hrmem hr2 hr3 hr5 hrnotS
  omega

lemma fermat_dvd_of_mod {a d : ℕ} (hmod : a % (2 * d) = d) : 2 ^ d + 1 ∣ 2 ^ a + 1 := by
  have ha : a = d * (2 * (a / (2 * d)) + 1) := by
    have hh := Nat.div_add_mod a (2 * d)
    rw [hmod] at hh
    nlinarith only [hh]
  rw [ha, pow_mul]
  simpa using Odd.nat_add_dvd_pow_add_pow (2 ^ d) 1 ⟨a / (2 * d), rfl⟩

lemma not_mod64_eq32 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hSz2 : ∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) (_ha16 : 16 ≤ padicValNat 2 n)
    (honly5 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) :
    padicValNat 2 n % 64 ≠ 32 := by
  intro hm64
  have hpos : 0 < n := hn.2
  have h2fac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hseed : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2.prod_eq_two_mul_up hn, add_comm, ← h2fac]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have h641p : Nat.Prime 641 := by norm_num
  have h641d : 641 ∣ 2 ^ 32 + 1 := by decide
  have h641n : 641 ∣ n :=
    (h641p.dvd_mul.mp ((h641d.trans (fermat_dvd_of_mod (d := 32) hm64)).trans hseed)).resolve_left (by decide)
  exact not_dvd_of_lt_2100_mod3_eq2 hpos hSz2 honly5 h641p (by decide) (by decide) (by decide) (by decide) h641n

lemma not_five_dvd_shift_of_ne_19 {n r : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hSz2 : ∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (hr : r ∈ n.primeFactors) (hrfac : n.factorization r = 1)
    (hr19 : r ≠ 19) : ¬ 5 ∣ 1 + r := by
  intro h5r
  have hpos : 0 < n := hn.2
  have hnotS : ∀ p : ℕ, p < 2100 → p ∉ S := fun p hp hm => by have := (hSz2 p hm).1; omega
  have f5 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2.factorization_eq_one_of_notMem
    hpos hS Nat.prime_five (by decide) h5 (hnotS 5 (by decide))
  have f19 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2.factorization_eq_one_of_notMem
    hpos hS (by decide) (by decide) h19 (hnotS 19 (by decide))
  have h19mem : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h19, hpos.ne'⟩
  have hsub : ({19, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  have hpair : (1 + 19) * (1 + r) ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2.prod_eq_two_mul_up hn]
    have hpr := Finset.prod_dvd_prod_of_subset ({19, r} : Finset ℕ) n.primeFactors
      (fun t => 1 + t ^ n.factorization t) hsub
    rw [Finset.prod_pair hr19.symm, f19, hrfac, pow_one, pow_one] at hpr
    exact hpr
  have h25 : 5 ^ 2 ∣ 2 * n := by rw [pow_two]; exact (mul_dvd_mul (by decide : 5 ∣ 1 + 19) h5r).trans hpair
  have hle := (Nat.factorization_le_iff_dvd (by decide : 5 ^ 2 ≠ 0)
    (Nat.mul_ne_zero (by decide) hpos.ne')).mpr h25 5
  rw [Nat.prime_five.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne (by decide : (5 : ℕ) ≠ 2),
    zero_add, f5] at hle
  exact absurd hle (by decide)

lemma not_49_dvd_shift {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hSz2 : ∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z)
    (h7 : 7 ∣ n) (hq : q ∈ n.primeFactors) (hqfac : n.factorization q = 1) :
    ¬ 49 ∣ 1 + q := by
  intro h49
  have hpos : 0 < n := hn.2
  have hnotS : 7 ∉ S := fun hm => by have := (hSz2 7 hm).1; omega
  have f7 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2.factorization_eq_one_of_notMem
    hpos hS (by decide) (by decide) h7 hnotS
  have hshift : 1 + q ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2.prod_eq_two_mul_up hn]
    simpa [hqfac] using Finset.dvd_prod_of_mem (fun t => 1 + t ^ n.factorization t) hq
  have h72 : 7 ^ 2 ∣ 2 * n := h49.trans hshift
  have hle := (Nat.factorization_le_iff_dvd (by decide : 7 ^ 2 ≠ 0)
    (Nat.mul_ne_zero (by decide) hpos.ne')).mpr h72 7
  rw [(by decide : Nat.Prime 7).factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne (by decide : (7 : ℕ) ≠ 2),
    zero_add, f7] at hle
  exact absurd hle (by decide)

lemma sieve_q_parent {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hSz2 : ∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z)
    (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (hnot13 : ¬ 13 ∣ n)
    (honly5 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1)
    (hq : q ∈ n.primeFactors) (hqfac : n.factorization q = 1)
    (hq55 : 55 ≤ q) (hq42 : q % 42 = 13) :
    ¬ 5 ∣ 1 + q ∧ ¬ 49 ∣ 1 + q ∧ (q = 223 ∨ 433 ≤ q) := by
  have hq19 : q ≠ 19 := by omega
  have hnot5 : ¬ 5 ∣ 1 + q := not_five_dvd_shift_of_ne_19 hn hS hSz2 h5 h19 hq hqfac hq19
  have hnot49 : ¬ 49 ∣ 1 + q := not_49_dvd_shift hn hS hSz2 h7 hq hqfac
  refine ⟨hnot5, hnot49, ?_⟩
  by_cases hge : 433 ≤ q
  · exact Or.inr hge
  · left
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hshift : 1 + q ∣ 2 * n := by
      rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2.prod_eq_two_mul_up hn]
      simpa [hqfac] using Finset.dvd_prod_of_mem (fun t => 1 + t ^ n.factorization t) hq
    have hk_eq : q = 42 * (q / 42) + 13 := by omega
    have hk_lo : 1 ≤ q / 42 := by omega
    have hk_hi : q / 42 ≤ 9 := by omega
    set k := q / 42
    interval_cases k
    · have hqval : q = 55 := by omega
      rw [hqval] at hqp; norm_num at hqp
    · have hqval : q = 97 := by omega
      rw [hqval] at hnot49; exact absurd (by decide : 49 ∣ 1 + 97) hnot49
    · have hqval : q = 139 := by omega
      rw [hqval] at hnot5; exact absurd (by decide : 5 ∣ 1 + 139) hnot5
    · have hqval : q = 181 := by omega
      rw [hqval] at hshift
      have h13n : 13 ∣ n :=
        ((by decide : Nat.Prime 13).dvd_mul.mp ((by decide : 13 ∣ 1 + 181).trans hshift)).resolve_left (by decide)
      exact absurd h13n hnot13
    · omega
    · have hqval : q = 265 := by omega
      rw [hqval] at hqp; norm_num at hqp
    · have hqval : q = 307 := by omega
      rw [hqval] at hshift
      have h11n : 11 ∣ n :=
        ((by decide : Nat.Prime 11).dvd_mul.mp ((by decide : 11 ∣ 1 + 307).trans hshift)).resolve_left (by decide)
      exact absurd h11n (not_dvd_of_lt_2100_mod3_eq2 hn.2 hSz2 honly5 (by decide) (by decide) (by decide) (by decide) (by decide))
    · have hqval : q = 349 := by omega
      rw [hqval] at hnot5; exact absurd (by decide : 5 ∣ 1 + 349) hnot5
    · have hqval : q = 391 := by omega
      rw [hqval] at hqp; norm_num at hqp

lemma sieve_p_parent {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hSz2 : ∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n)
    (hp : p ∈ n.primeFactors) (hpfac : n.factorization p = 1) (hp114 : p % 114 = 37) :
    ¬ 5 ∣ 1 + p ∧ (p = 37 ∨ p = 151 ∨ 607 ≤ p) := by
  have hp19 : p ≠ 19 := by omega
  have hnot5 : ¬ 5 ∣ 1 + p := not_five_dvd_shift_of_ne_19 hn hS hSz2 h5 h19 hp hpfac hp19
  refine ⟨hnot5, ?_⟩
  by_cases hge : 607 ≤ p
  · exact Or.inr (Or.inr hge)
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hk_eq : p = 114 * (p / 114) + 37 := by omega
    have hk_hi : p / 114 ≤ 4 := by omega
    set k := p / 114
    interval_cases k
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · have hpval : p = 265 := by omega
      rw [hpval] at hpp; norm_num at hpp
    · have hpval : p = 379 := by omega
      rw [hpval] at hnot5; exact absurd (by decide : 5 ∣ 1 + 379) hnot5
    · have hpval : p = 493 := by omega
      rw [hpval] at hpp; norm_num at hpp

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2.H2 := by
  rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩ ⟨A₃, hA₃⟩ ⟨A₄, hA₄⟩
  refine ⟨max A₁ (max A₂ (max A₃ A₄)), ?_⟩
  intro n hn hnsq S hS hSz hSprod ha16 h16 h3 h5 h7 h19 hnot13 honly5 hq_ex hp_ex
  have hSz2 := mem_S_ge_2100 hSz hSprod
  have hnot64 := not_mod64_eq32 hn hSz2 ha16 honly5
  obtain ⟨q, hq_mem, hqnotS, hqfac, hq55, hq42, h7q, h7uniq⟩ := hq_ex
  obtain ⟨p, hp_mem, hpnotS, hpfac, _, hp114, h19p, h19uniq⟩ := hp_ex
  obtain ⟨hq_not5, hq_not49, hq_cases⟩ :=
    sieve_q_parent hn hS hSz2 h5 h7 h19 hnot13 honly5 hq_mem hqfac hq55 hq42
  obtain ⟨hp_not5, hp_cases⟩ :=
    sieve_p_parent hn hS hSz2 h5 h19 hp_mem hpfac hp114
  rcases hq_cases with rfl | hq433
  · have h223n : 223 ∣ n := Nat.dvd_of_mem_primeFactors hq_mem
    rcases hp_cases with rfl | rfl | hp607
    · exact (hA₁ n hn hnsq S hS hSz2 hSprod ha16 h16 hnot64 h3 h5 h7 h19 hnot13 honly5
        h223n hqfac (Or.inl (Nat.dvd_of_mem_primeFactors hp_mem))).trans (le_max_left _ _)
    · exact (hA₁ n hn hnsq S hS hSz2 hSprod ha16 h16 hnot64 h3 h5 h7 h19 hnot13 honly5
        h223n hqfac (Or.inr (Nat.dvd_of_mem_primeFactors hp_mem))).trans (le_max_left _ _)
    · exact (hA₂ n hn hnsq S hS hSz2 hSprod ha16 h16 hnot64 h3 h5 h7 h19 hnot13 honly5
        h223n hqfac ⟨p, hp_mem, hpnotS, hpfac, hp607, hp114, h19p, hp_not5, h19uniq⟩).trans
        ((le_max_left A₂ _).trans (le_max_right A₁ _))
  · have hq_wit := (⟨q, hq_mem, hqnotS, hqfac, hq433, hq42, h7q, hq_not5, hq_not49, h7uniq⟩ :
      ∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ 433 ≤ q ∧ q % 42 = 13 ∧
        7 ∣ 1 + q ∧ ¬ 5 ∣ 1 + q ∧ ¬ 49 ∣ 1 + q ∧
        ∀ r ∈ n.primeFactors.erase q, ¬ 7 ∣ 1 + r ^ n.factorization r)
    rcases hp_cases with rfl | rfl | hp607
    · exact (hA₃ n hn hnsq S hS hSz2 hSprod ha16 h16 hnot64 h3 h5 h7 h19 hnot13 honly5
        hq_wit (Or.inl (Nat.dvd_of_mem_primeFactors hp_mem))).trans
        (((le_max_left A₃ A₄).trans (le_max_right A₂ _)).trans (le_max_right A₁ _))
    · exact (hA₃ n hn hnsq S hS hSz2 hSprod ha16 h16 hnot64 h3 h5 h7 h19 hnot13 honly5
        hq_wit (Or.inr (Nat.dvd_of_mem_primeFactors hp_mem))).trans
        (((le_max_left A₃ A₄).trans (le_max_right A₂ _)).trans (le_max_right A₁ _))
    · exact (hA₄ n hn hnsq S hS hSz2 hSprod ha16 h16 hnot64 h3 h5 h7 h19 hnot13 honly5
        hq_wit ⟨p, hp_mem, hpnotS, hpfac, hp607, hp114, h19p, hp_not5, h19uniq⟩).trans
        (((le_max_right A₃ A₄).trans (le_max_right A₂ _)).trans (le_max_right A₁ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1
