import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H2_R2

/-!
# Admissible `2100 ≤ z` sieve, `a % 64 ≠ 32`, and dual CRT parent elimination in H2.R1.H2.R2.H2

Reduction of `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H2.R2.H2` (non-19 core with unique simple
5-parent `p % 30 = 19`, `79 ≤ p`, and unique simple 7-parent `q % 42 = 13`, `13 ≤ q`):
1. Admissibility forces `∀ z ∈ S, 2100 ≤ z`, excluding every prime `r < 2100` with `r % 3 = 2`
   (`r ≠ 2, 5`) from dividing `n`, and unconditionally proving `padicValNat 2 n % 64 ≠ 32`.
2. Sieving `p % 30 = 19` (`79 ≤ p`) using `¬ 25 ∣ 1 + p`, `¬ 19 ∣ n`, and `¬ 11, 23, 41 ∣ n`
   eliminates 16 candidates below `619`, proving `p = 79 ∨ p = 139 ∨ 619 ≤ p`.
3. Whenever `p = 139`, `7 ∣ 1 + 139 = 140` forces `q = p = 139` by uniqueness of the 7-parent (`H1`).
4. When `p ≠ 139`, uniqueness of `p` forces `q ≠ 139`, and sieving `q % 42 = 13` using `¬ 49 ∣ 1 + q`,
   `¬ 25 ∣ 1 + q`, and `¬ 11 ∣ n` eliminates `55, 97, 139, 265, 307, 349, 391`, proving
   `q = 13 ∨ q = 181 ∨ q = 223 ∨ 433 ≤ q`.

This splits cleanly into `H1` (`p = q = 139`), `H2` (`p = 79`), `H3` (`619 ≤ p ∧ q ∈ {13, 181, 223}`),
and `H4` (`619 ≤ p ∧ 433 ≤ q`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H2_R2_H2_R1

open scoped Classical

/-- Shared parent `p = q = 139` (`139 ∣ n`, `n.factorization 139 = 1`) with `2100 ≤ z` and
`a % 64 ≠ 32`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 19 ∣ n →
    (∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → r ≠ 5 → r ∉ S → r % 3 = 1) →
    139 ∣ n → n.factorization 139 = 1 →
    padicValNat 2 n ≤ A

/-- `p = 79` (`79 ∣ n`) with sieved `7`-parent `q ∈ {13, 181, 223} ∨ 433 ≤ q`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 19 ∣ n →
    (∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → r ≠ 5 → r ∉ S → r % 3 = 1) →
    79 ∣ n → n.factorization 79 = 1 →
    (13 ∣ n ∨ 181 ∣ n ∨ 223 ∣ n ∨
      ∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ 433 ≤ q ∧ q % 42 = 13 ∧ 7 ∣ 1 + q) →
    padicValNat 2 n ≤ A

/-- Large `5`-parent `619 ≤ p` (`p % 30 = 19`) with small `7`-parent `q ∈ {13, 181, 223}`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 19 ∣ n →
    (∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → r ≠ 5 → r ∉ S → r % 3 = 1) →
    (∃ p ∈ n.primeFactors, p ∉ S ∧ n.factorization p = 1 ∧ 619 ≤ p ∧ p % 30 = 19 ∧
      5 ∣ 1 + p ∧ ¬ 25 ∣ 1 + p) →
    (13 ∣ n ∨ 181 ∣ n ∨ 223 ∣ n) →
    padicValNat 2 n ≤ A

/-- Both parents large: `619 ≤ p` (`p % 30 = 19`) and `433 ≤ q` (`q % 42 = 13`). -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 19 ∣ n →
    (∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → r ≠ 5 → r ∉ S → r % 3 = 1) →
    (∃ p ∈ n.primeFactors, p ∉ S ∧ n.factorization p = 1 ∧ 619 ≤ p ∧ p % 30 = 19 ∧
      5 ∣ 1 + p ∧ ¬ 25 ∣ 1 + p) →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ 433 ≤ q ∧ q % 42 = 13 ∧
      7 ∣ 1 + q ∧ ¬ 49 ∣ 1 + q) →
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
    calc a = 2 * d * (a / (2 * d)) + a % (2 * d) := (Nat.div_add_mod a (2 * d)).symm
      _ = 2 * d * (a / (2 * d)) + d := by rw [hmod]
      _ = d * (2 * (a / (2 * d)) + 1) := by ring
  rw [ha, pow_mul]
  simpa using Odd.nat_add_dvd_pow_add_pow (2 ^ d) 1 ⟨a / (2 * d), rfl⟩

lemma not_mod64_eq32 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hSz2 : ∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) (ha16 : 16 ≤ padicValNat 2 n)
    (honly5 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) :
    padicValNat 2 n % 64 ≠ 32 := by
  intro hm64
  have hpos : 0 < n := hn.2
  have h2fac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hseed : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H2_R2.prod_eq_two_mul_up hn, add_comm, ← h2fac]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have h641p : Nat.Prime 641 := by norm_num
  have h641n : 641 ∣ n :=
    (h641p.dvd_mul.mp (((by decide : 641 ∣ 2 ^ 32 + 1).trans (fermat_dvd_of_mod (d := 32) hm64)).trans hseed)).resolve_left (by decide)
  exact not_dvd_of_lt_2100_mod3_eq2 hpos hSz2 honly5 h641p (by decide) (by decide) (by decide) (by decide) h641n

lemma not_sq_dvd_shift {n c r : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hSz2 : ∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z)
    (hc : c.Prime) (hc2 : c ≠ 2) (hclt : c < 2100) (hcn : c ∣ n)
    (hr : r ∈ n.primeFactors) (hrfac : n.factorization r = 1) : ¬ c ^ 2 ∣ 1 + r := by
  intro hc2r
  have hpos : 0 < n := hn.2
  have hcnotS : c ∉ S := fun hm => by have := (hSz2 c hm).1; omega
  have fc := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H2_R2.factorization_eq_one_of_notMem
    hpos hS hc hc2 hcn hcnotS
  have hshift : 1 + r ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H2_R2.prod_eq_two_mul_up hn]
    simpa [hrfac] using Finset.dvd_prod_of_mem (fun t => 1 + t ^ n.factorization t) hr
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hc.ne_zero)
    (Nat.mul_ne_zero (by decide) hpos.ne')).mpr (hc2r.trans hshift) c
  rw [hc.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne hc2, zero_add, fc] at hle
  exact absurd hle (by decide)

lemma sieve_p_parent {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hSz2 : ∀ w ∈ S, 2100 ≤ w ∧ S.card + 3 ≤ w)
    (h5 : 5 ∣ n) (hnot19 : ¬ 19 ∣ n)
    (honly5 : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → r ≠ 5 → r ∉ S → r % 3 = 1)
    (hp : p ∈ n.primeFactors) (hpfac : n.factorization p = 1) (hp79 : 79 ≤ p) (hp30 : p % 30 = 19) :
    ¬ 25 ∣ 1 + p ∧ (p = 79 ∨ p = 139 ∨ 619 ≤ p) := by
  have hnot25 : ¬ 25 ∣ 1 + p := by
    simpa using not_sq_dvd_shift hn hS hSz2 Nat.prime_five (by decide) (by decide) h5 hp hpfac
  refine ⟨hnot25, ?_⟩
  by_cases hge : 619 ≤ p
  · exact Or.inr (Or.inr hge)
  · have hpos : 0 < n := hn.2
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hshift : 1 + p ∣ 2 * n := by
      rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H2_R2.prod_eq_two_mul_up hn]
      simpa [hpfac] using Finset.dvd_prod_of_mem (fun t => 1 + t ^ n.factorization t) hp
    have hnot11 := not_dvd_of_lt_2100_mod3_eq2 (r := 11) hpos hSz2 honly5 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hnot23 := not_dvd_of_lt_2100_mod3_eq2 (r := 23) hpos hSz2 honly5 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hnot41 := not_dvd_of_lt_2100_mod3_eq2 (r := 41) hpos hSz2 honly5 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hk_eq : p = 30 * (p / 30) + 19 := by omega
    have hk_lo : 2 ≤ p / 30 := by omega
    have hk_hi : p / 30 ≤ 19 := by omega
    set k := p / 30
    interval_cases k
    · exact Or.inl (by omega)
    · have hpv : p = 109 := by omega
      rw [hpv] at hshift
      exact absurd (((by decide : Nat.Prime 11).dvd_mul.mp ((by decide : 11 ∣ 1 + 109).trans hshift)).resolve_left (by decide)) hnot11
    · exact Or.inr (Or.inl (by omega))
    · have hpv : p = 169 := by omega
      rw [hpv] at hpp; norm_num at hpp
    · have hpv : p = 199 := by omega
      rw [hpv] at hnot25; exact absurd (by decide : 25 ∣ 1 + 199) hnot25
    · have hpv : p = 229 := by omega
      rw [hpv] at hshift
      exact absurd (((by decide : Nat.Prime 23).dvd_mul.mp ((by decide : 23 ∣ 1 + 229).trans hshift)).resolve_left (by decide)) hnot23
    · have hpv : p = 259 := by omega
      rw [hpv] at hpp; norm_num at hpp
    · have hpv : p = 289 := by omega
      rw [hpv] at hpp; norm_num at hpp
    · have hpv : p = 319 := by omega
      rw [hpv] at hpp; norm_num at hpp
    · have hpv : p = 349 := by omega
      rw [hpv] at hnot25; exact absurd (by decide : 25 ∣ 1 + 349) hnot25
    · have hpv : p = 379 := by omega
      rw [hpv] at hshift
      exact absurd (((by decide : Nat.Prime 19).dvd_mul.mp ((by decide : 19 ∣ 1 + 379).trans hshift)).resolve_left (by decide)) hnot19
    · have hpv : p = 409 := by omega
      rw [hpv] at hshift
      exact absurd (((by decide : Nat.Prime 41).dvd_mul.mp ((by decide : 41 ∣ 1 + 409).trans hshift)).resolve_left (by decide)) hnot41
    · have hpv : p = 439 := by omega
      rw [hpv] at hshift
      exact absurd (((by decide : Nat.Prime 11).dvd_mul.mp ((by decide : 11 ∣ 1 + 439).trans hshift)).resolve_left (by decide)) hnot11
    · have hpv : p = 469 := by omega
      rw [hpv] at hpp; norm_num at hpp
    · have hpv : p = 499 := by omega
      rw [hpv] at hnot25; exact absurd (by decide : 25 ∣ 1 + 499) hnot25
    · have hpv : p = 529 := by omega
      rw [hpv] at hpp; norm_num at hpp
    · have hpv : p = 559 := by omega
      rw [hpv] at hpp; norm_num at hpp
    · have hpv : p = 589 := by omega
      rw [hpv] at hpp; norm_num at hpp

lemma sieve_q_parent {n p q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hSz2 : ∀ w ∈ S, 2100 ≤ w ∧ S.card + 3 ≤ w)
    (h5 : 5 ∣ n) (h7 : 7 ∣ n)
    (honly5 : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → r ≠ 5 → r ∉ S → r % 3 = 1)
    (hpne139 : p ≠ 139) (h5uniq : ∀ r ∈ n.primeFactors.erase p, ¬ 5 ∣ 1 + r ^ n.factorization r)
    (hq : q ∈ n.primeFactors) (hqfac : n.factorization q = 1) (hq42 : q % 42 = 13) :
    ¬ 49 ∣ 1 + q ∧ (q = 13 ∨ q = 181 ∨ q = 223 ∨ 433 ≤ q) := by
  have hnot49 : ¬ 49 ∣ 1 + q := by
    simpa using not_sq_dvd_shift hn hS hSz2 (by decide : Nat.Prime 7) (by decide) (by decide) h7 hq hqfac
  have hnot25 : ¬ 25 ∣ 1 + q := by
    simpa using not_sq_dvd_shift hn hS hSz2 Nat.prime_five (by decide) (by decide) h5 hq hqfac
  refine ⟨hnot49, ?_⟩
  by_cases hge : 433 ≤ q
  · exact Or.inr (Or.inr (Or.inr hge))
  · have hpos : 0 < n := hn.2
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hshift : 1 + q ∣ 2 * n := by
      rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H2_R2.prod_eq_two_mul_up hn]
      simpa [hqfac] using Finset.dvd_prod_of_mem (fun t => 1 + t ^ n.factorization t) hq
    have hnot11 := not_dvd_of_lt_2100_mod3_eq2 (r := 11) hpos hSz2 honly5 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hk_eq : q = 42 * (q / 42) + 13 := by omega
    have hk_hi : q / 42 ≤ 9 := by omega
    set k := q / 42
    interval_cases k
    · exact Or.inl (by omega)
    · have hqv : q = 55 := by omega
      rw [hqv] at hqp; norm_num at hqp
    · have hqv : q = 97 := by omega
      rw [hqv] at hnot49; exact absurd (by decide : 49 ∣ 1 + 97) hnot49
    · have hqv : q = 139 := by omega
      have hqpne : q ≠ p := by omega
      have h := h5uniq q (Finset.mem_erase.mpr ⟨hqpne, hq⟩)
      rw [hqfac, pow_one, hqv] at h
      exact absurd (by decide : 5 ∣ 1 + 139) h
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · have hqv : q = 265 := by omega
      rw [hqv] at hqp; norm_num at hqp
    · have hqv : q = 307 := by omega
      rw [hqv] at hshift
      exact absurd (((by decide : Nat.Prime 11).dvd_mul.mp ((by decide : 11 ∣ 1 + 307).trans hshift)).resolve_left (by decide)) hnot11
    · have hqv : q = 349 := by omega
      rw [hqv] at hnot25; exact absurd (by decide : 25 ∣ 1 + 349) hnot25
    · have hqv : q = 391 := by omega
      rw [hqv] at hqp; norm_num at hqp

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H2_R2.H2 := by
  rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩ ⟨A₃, hA₃⟩ ⟨A₄, hA₄⟩
  refine ⟨max A₁ (max A₂ (max A₃ A₄)), ?_⟩
  intro n hn hnsq S hS hSz hSprod ha16 h16 h3 h5 h7 hnot19 honly5
    ⟨p, hp_mem, hpnotS, hpfac, hp79, hp30, h5p, h5uniq⟩
    ⟨q, hq_mem, hqnotS, hqfac, _, hq42, h7q, _⟩
  have hSz2 := mem_S_ge_2100 hSz hSprod
  have hnot64 := not_mod64_eq32 hn hSz2 ha16 honly5
  obtain ⟨hp_not25, hp_cases⟩ := sieve_p_parent hn hS hSz2 h5 hnot19 honly5 hp_mem hpfac hp79 hp30
  rcases hp_cases with rfl | rfl | hp619
  · obtain ⟨_, hq_cases⟩ := sieve_q_parent hn hS hSz2 h5 h7 honly5 (by decide) h5uniq hq_mem hqfac hq42
    have hq_disj : 13 ∣ n ∨ 181 ∣ n ∨ 223 ∣ n ∨
        ∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ 433 ≤ q ∧ q % 42 = 13 ∧ 7 ∣ 1 + q := by
      rcases hq_cases with rfl | rfl | rfl | hq433
      · exact Or.inl (Nat.dvd_of_mem_primeFactors hq_mem)
      · exact Or.inr (Or.inl (Nat.dvd_of_mem_primeFactors hq_mem))
      · exact Or.inr (Or.inr (Or.inl (Nat.dvd_of_mem_primeFactors hq_mem)))
      · exact Or.inr (Or.inr (Or.inr ⟨q, hq_mem, hqnotS, hqfac, hq433, hq42, h7q⟩))
    exact (hA₂ n hn hnsq S hS hSz2 hSprod ha16 h16 hnot64 h3 h5 h7 hnot19 honly5
      (Nat.dvd_of_mem_primeFactors hp_mem) hpfac hq_disj).trans ((le_max_left A₂ _).trans (le_max_right A₁ _))
  · exact (hA₁ n hn hnsq S hS hSz2 hSprod ha16 h16 hnot64 h3 h5 h7 hnot19 honly5
      (Nat.dvd_of_mem_primeFactors hp_mem) hpfac).trans (le_max_left _ _)
  · have hpne139 : p ≠ 139 := by omega
    obtain ⟨hq_not49, hq_cases⟩ := sieve_q_parent hn hS hSz2 h5 h7 honly5 hpne139 h5uniq hq_mem hqfac hq42
    have hp_wit : ∃ p ∈ n.primeFactors, p ∉ S ∧ n.factorization p = 1 ∧ 619 ≤ p ∧ p % 30 = 19 ∧
        5 ∣ 1 + p ∧ ¬ 25 ∣ 1 + p := ⟨p, hp_mem, hpnotS, hpfac, hp619, hp30, h5p, hp_not25⟩
    rcases hq_cases with rfl | rfl | rfl | hq433
    · exact (hA₃ n hn hnsq S hS hSz2 hSprod ha16 h16 hnot64 h3 h5 h7 hnot19 honly5 hp_wit
        (Or.inl (Nat.dvd_of_mem_primeFactors hq_mem))).trans
        (((le_max_left A₃ A₄).trans (le_max_right A₂ _)).trans (le_max_right A₁ _))
    · exact (hA₃ n hn hnsq S hS hSz2 hSprod ha16 h16 hnot64 h3 h5 h7 hnot19 honly5 hp_wit
        (Or.inr (Or.inl (Nat.dvd_of_mem_primeFactors hq_mem)))).trans
        (((le_max_left A₃ A₄).trans (le_max_right A₂ _)).trans (le_max_right A₁ _))
    · exact (hA₃ n hn hnsq S hS hSz2 hSprod ha16 h16 hnot64 h3 h5 h7 hnot19 honly5 hp_wit
        (Or.inr (Or.inr (Nat.dvd_of_mem_primeFactors hq_mem)))).trans
        (((le_max_left A₃ A₄).trans (le_max_right A₂ _)).trans (le_max_right A₁ _))
    · exact (hA₄ n hn hnsq S hS hSz2 hSprod ha16 h16 hnot64 h3 h5 h7 hnot19 honly5 hp_wit
        ⟨q, hq_mem, hqnotS, hqfac, hq433, hq42, h7q, hq_not49⟩).trans
        (((le_max_right A₃ A₄).trans (le_max_right A₂ _)).trans (le_max_right A₁ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H2_R2_H2_R1
