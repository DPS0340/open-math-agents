import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2

/-!
# Admissible lower bound `2100 ≤ z`, elimination of `a % 64 = 32`, odd-exponent core parity,
and `65537` exponent rigidity in H2.R1.H1.R2.H1

Reduction of `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H1` (the repeated-core supply branch for
`7` or `19` in the 19-core):
1. Admissibility `(z + 1) / (z - 3) ≤ 2101 / 2097` unconditionally forces `2100 ≤ z` for every
   `z ∈ S`, excluding every prime `r < 2100` with `r % 3 = 2` (`r ≠ 2, 5`) from dividing `n`.
2. In particular `¬ 641 ∣ n`, eliminating `padicValNat 2 n % 64 = 32` unconditionally (since
   `641 ∣ 2^32 + 1 ∣ 2^a + 1`). Thus either `a % 32 = 16` (forcing `65537 ∈ S`, `S.card ≤ 121`,
   and `16 ∣ n.factorization 65537` via `3, 5, 17, 257`) or `64 ≤ a ∧ 64 ∣ a` (forcing
   `q % 128 = 1` for every prime `q ∣ 2^a + 1`).
3. Since `-1` is a quadratic non-residue modulo both `7` and `19`, any `z ∈ S` with
   `7 ∣ 1 + z ^ e_z` or `19 ∣ 1 + z ^ e_z` must have `Odd e_z`, `3 ≤ e_z`, and `z + 1 ∣ 2 * n`.

Combining `(7-core vs 19-core)` with `(a % 32 = 16 vs 64 ∣ a)` produces the 4-way reduction `H1..H4`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R2

open scoped Classical

/-- `7`-core supply (`Odd e_z`, `3 ≤ e_z`, `z + 1 ∣ 2 * n`) with `a % 32 = 16`, `65537 ∈ S`,
`S.card ≤ 121`, `16 ∣ n.factorization 65537`, and `∀ z ∈ S, 2100 ≤ z`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S → S.card ≤ 121 → 16 ∣ n.factorization 65537 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (∃ z ∈ S, Odd (n.factorization z) ∧ 3 ≤ n.factorization z ∧ z + 1 ∣ 2 * n ∧
      7 ∣ 1 + z ^ n.factorization z) →
    padicValNat 2 n ≤ A

/-- `7`-core supply (`Odd e_z`, `3 ≤ e_z`, `z + 1 ∣ 2 * n`) with `64 ≤ a`, `64 ∣ a`,
`∀ q ∣ 2^a + 1, q % 128 = 1`, and `∀ z ∈ S, 2100 ≤ z`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    64 ≤ padicValNat 2 n → 64 ∣ padicValNat 2 n →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 128 = 1) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (∃ z ∈ S, Odd (n.factorization z) ∧ 3 ≤ n.factorization z ∧ z + 1 ∣ 2 * n ∧
      7 ∣ 1 + z ^ n.factorization z) →
    padicValNat 2 n ≤ A

/-- `19`-core supply (`Odd e_z`, `3 ≤ e_z`, `z + 1 ∣ 2 * n`) with `a % 32 = 16`, `65537 ∈ S`,
`S.card ≤ 121`, `16 ∣ n.factorization 65537`, and `∀ z ∈ S, 2100 ≤ z`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S → S.card ≤ 121 → 16 ∣ n.factorization 65537 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (∃ z ∈ S, Odd (n.factorization z) ∧ 3 ≤ n.factorization z ∧ z + 1 ∣ 2 * n ∧
      19 ∣ 1 + z ^ n.factorization z) →
    padicValNat 2 n ≤ A

/-- `19`-core supply (`Odd e_z`, `3 ≤ e_z`, `z + 1 ∣ 2 * n`) with `64 ≤ a`, `64 ∣ a`,
`∀ q ∣ 2^a + 1, q % 128 = 1`, and `∀ z ∈ S, 2100 ≤ z`. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    64 ≤ padicValNat 2 n → 64 ∣ padicValNat 2 n →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 128 = 1) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (∃ z ∈ S, Odd (n.factorization z) ∧ 3 ≤ n.factorization z ∧ z + 1 ∣ 2 * n ∧
      19 ∣ 1 + z ^ n.factorization z) →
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
  have hcard1 : (1 : ℚ) ≤ (S.card : ℚ) := by
    exact_mod_cast Finset.one_le_card.mpr ⟨z, hz⟩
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

lemma card_le_121_of_65537 {S : Finset ℕ}
    (hSz : ∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z)
    (hSprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hmem : 65537 ∈ S) : S.card ≤ 121 := by
  have hge1 : ∀ w ∈ S, (1 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) := by
    intro w hw
    have hden : (0 : ℚ) < (w : ℚ) - 2 - (S.card : ℚ) := by
      have : (S.card : ℚ) + 3 ≤ (w : ℚ) := by exact_mod_cast (hSz w hw).2
      linarith
    rw [one_le_div hden]
    have : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
    linarith
  have hsingle : ((65537 : ℚ) + 1) / ((65537 : ℚ) - 2 - (S.card : ℚ)) ≤ 2101 / 2097 := by
    refine le_trans ?_ hSprod
    rw [← Finset.mul_prod_erase S _ hmem]
    exact le_mul_of_one_le_right (by linarith [hge1 65537 hmem])
      (Finset.one_le_prod fun w hw => hge1 w (Finset.mem_of_mem_erase hw))
  have hden : (0 : ℚ) < (65537 : ℚ) - 2 - (S.card : ℚ) := by
    have : (S.card : ℚ) + 3 ≤ (65537 : ℚ) := by exact_mod_cast (hSz 65537 hmem).2
    linarith
  have hmul : ((65537 : ℚ) + 1) * 2097 ≤ 2101 * ((65537 : ℚ) - 2 - (S.card : ℚ)) :=
    (div_le_div_iff₀ hden (by norm_num : (0 : ℚ) < 2097)).mp hsingle
  have hcard_lt : (S.card : ℚ) < 122 := by linarith
  have hnat : S.card < 122 := by exact_mod_cast hcard_lt
  omega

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

lemma pow_add_one_dvd_of_mod {b e d : ℕ} (hmod : e % (2 * d) = d) : b ^ d + 1 ∣ 1 + b ^ e := by
  have he : e = d * (2 * (e / (2 * d)) + 1) := by
    have hh := Nat.div_add_mod e (2 * d)
    rw [hmod] at hh
    nlinarith only [hh]
  rw [he, pow_mul, add_comm 1 _]
  simpa using Odd.nat_add_dvd_pow_add_pow (b ^ d) 1 ⟨e / (2 * d), rfl⟩

lemma odd_core_of_dvd_seven {n z : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hzS : z ∈ S) (h7z : 7 ∣ 1 + z ^ n.factorization z) :
    Odd (n.factorization z) ∧ 3 ≤ n.factorization z ∧ z + 1 ∣ 2 * n := by
  obtain ⟨hzp, _, hz2d⟩ := (hS z).mp hzS
  have hge2 : 2 ≤ n.factorization z := (hzp.pow_dvd_iff_le_factorization hn.2.ne').mp hz2d
  have hodd : Odd (n.factorization z) := by
    by_contra hnot
    obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hnot
    have h0 := Nat.mod_eq_zero_of_dvd h7z
    rw [hk, show k + k = k * 2 by omega, pow_mul, Nat.add_mod, Nat.pow_mod] at h0
    have hlt : (z ^ k) % 7 < 7 := Nat.mod_lt _ (by decide)
    interval_cases ((z ^ k) % 7) <;> norm_num at h0
  have hge3 : 3 ≤ n.factorization z := by obtain ⟨k, hk⟩ := hodd; omega
  have hmem : z ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hzp, (dvd_pow_self z (by decide : 2 ≠ 0)).trans hz2d, hn.2.ne'⟩
  have hshift : 1 + z ^ n.factorization z ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2.prod_eq_two_mul_up hn]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem
  have hz1 : z + 1 ∣ 1 + z ^ n.factorization z := by
    rw [add_comm 1 _]; simpa using hodd.nat_add_dvd_pow_add_pow z 1
  exact ⟨hodd, hge3, hz1.trans hshift⟩

lemma odd_core_of_dvd_nineteen {n z : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hzS : z ∈ S) (h19z : 19 ∣ 1 + z ^ n.factorization z) :
    Odd (n.factorization z) ∧ 3 ≤ n.factorization z ∧ z + 1 ∣ 2 * n := by
  obtain ⟨hzp, _, hz2d⟩ := (hS z).mp hzS
  have hge2 : 2 ≤ n.factorization z := (hzp.pow_dvd_iff_le_factorization hn.2.ne').mp hz2d
  have hodd : Odd (n.factorization z) := by
    by_contra hnot
    obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hnot
    have h0 := Nat.mod_eq_zero_of_dvd h19z
    rw [hk, show k + k = k * 2 by omega, pow_mul, Nat.add_mod, Nat.pow_mod] at h0
    have hlt : (z ^ k) % 19 < 19 := Nat.mod_lt _ (by decide)
    interval_cases ((z ^ k) % 19) <;> norm_num at h0
  have hge3 : 3 ≤ n.factorization z := by obtain ⟨k, hk⟩ := hodd; omega
  have hmem : z ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hzp, (dvd_pow_self z (by decide : 2 ≠ 0)).trans hz2d, hn.2.ne'⟩
  have hshift : 1 + z ^ n.factorization z ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2.prod_eq_two_mul_up hn]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem
  have hz1 : z + 1 ∣ 1 + z ^ n.factorization z := by
    rw [add_comm 1 _]; simpa using hodd.nat_add_dvd_pow_add_pow z 1
  exact ⟨hodd, hge3, hz1.trans hshift⟩

lemma mod_pow2_of_dvd_two_pow_add_one {q a t : ℕ} (hq : q.Prime) (ha : 1 ≤ a)
    (hdvd_a : 2 ^ t ∣ a) (hdvd : q ∣ 2 ^ a + 1) : q % (2 ^ (t + 1)) = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨k, rfl⟩ := hdvd_a
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hpow : 2 ∣ 2 ^ (2 ^ t * k) := dvd_pow_self 2 (by omega)
    have : 2 ∣ 1 := (Nat.dvd_add_iff_right hpow).mpr hdvd
    omega
  have hcast : ((2 ^ (2 ^ t * k) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at hcast
  have hneg : ((2 : ZMod q) ^ k) ^ (2 ^ t) = -1 := by
    rw [← pow_mul, mul_comm k (2 ^ t)]
    exact eq_neg_of_add_eq_zero_left hcast
  have hne0 : ((2 : ZMod q) ^ k) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by positivity : 2 ^ t ≠ 0)] at hneg
    have h01 : (0 : ZMod q) = 1 := by
      have := congrArg Neg.neg hneg
      simp at this
    exact zero_ne_one h01
  let u : (ZMod q)ˣ := Units.mk0 ((2 : ZMod q) ^ k) hne0
  have hut : u ^ (2 ^ t) = -1 := Units.ext (by simpa [u] using hneg)
  have hut1 : u ^ (2 ^ (t + 1)) = 1 := by
    rw [pow_succ, pow_mul, hut]
    exact Units.ext (by simp)
  have hne1 : u ^ (2 ^ t) ≠ 1 := by
    rw [hut]
    intro heq
    have h2z : (2 : ZMod q) = 0 := by
      have hval := congrArg Units.val heq
      simp only [Units.val_neg, Units.val_one] at hval
      have : (1 : ZMod q) + 1 = 0 := by
        calc
          (1 : ZMod q) + 1 = 1 + -1 := by rw [hval]
          _ = 0 := add_neg_cancel 1
      simpa [one_add_one_eq_two] using this
    have h2dvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2z)
    exact hq2 ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp h2dvd).symm
  have hord : orderOf u = 2 ^ (t + 1) := by
    have hd : orderOf u ∣ 2 ^ (t + 1) := orderOf_dvd_of_pow_eq_one hut1
    obtain ⟨j, hjle, hjeq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have hnotle : ¬ j ≤ t := by
      intro hjt
      have hdt : orderOf u ∣ 2 ^ t := by rw [hjeq]; exact Nat.pow_dvd_pow 2 hjt
      exact hne1 (orderOf_dvd_iff_pow_eq_one.mp hdt)
    have hjeqt : j = t + 1 := by omega
    rw [hjeq, hjeqt]
  have hdiv : 2 ^ (t + 1) ∣ q - 1 := by
    have hc : orderOf u ∣ Fintype.card (ZMod q)ˣ := orderOf_dvd_card
    rwa [hord, ZMod.card_units_eq_totient, Nat.totient_prime hq] at hc
  obtain ⟨r, hr⟩ := hdiv
  have hqge : 1 ≤ q := hq.one_lt.le
  have hqeq : q = 2 ^ (t + 1) * r + 1 := by omega
  have hlt1 : 1 < 2 ^ (t + 1) := by
    have : 2 ^ 1 ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [hqeq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt1]

lemma sixteen_dvd_exp_65537 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hSz2 : ∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h19 : 19 ∣ n)
    (honly5 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1)
    (h65537 : 65537 ∈ S) : 16 ∣ n.factorization 65537 := by
  have hpos : 0 < n := hn.2
  have hbal := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2.prod_eq_two_mul_up hn
  have hnotS : ∀ p : ℕ, p < 2100 → p ∉ S := fun p hp hm => by have := (hSz2 p hm).1; omega
  have f3 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2.factorization_eq_one_of_notMem
    hpos hS Nat.prime_three (by decide) h3 (hnotS 3 (by decide))
  have f5 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2.factorization_eq_one_of_notMem
    hpos hS Nat.prime_five (by decide) h5 (hnotS 5 (by decide))
  have f19 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2.factorization_eq_one_of_notMem
    hpos hS (by decide) (by decide) h19 (hnotS 19 (by decide))
  have h65p : Nat.Prime 65537 := by norm_num
  have h65mem : 65537 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨h65p, (dvd_pow_self 65537 (by decide : 2 ≠ 0)).trans ((hS 65537).mp h65537).2.2, hpos.ne'⟩
  have h5mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5, hpos.ne'⟩
  have h19mem : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h19, hpos.ne'⟩
  have h65shift : 1 + 65537 ^ n.factorization 65537 ∣ 2 * n := by
    rw [← hbal]; exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) h65mem
  have h2dvd : 2 ∣ n.factorization 65537 := by
    by_contra hnot2
    have hodd : Odd (n.factorization 65537) := Nat.odd_iff.mpr (by omega)
    have h3shift : 3 ∣ 1 + 65537 ^ n.factorization 65537 := by
      have hd : 65537 + 1 ∣ 1 + 65537 ^ n.factorization 65537 := by
        rw [add_comm 1 _]; simpa using hodd.nat_add_dvd_pow_add_pow 65537 1
      exact (by decide : 3 ∣ 65537 + 1).trans hd
    have hsub : ({5, 65537} : Finset ℕ) ⊆ n.primeFactors := by
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> assumption
    have hpair : (1 + 5) * (1 + 65537 ^ n.factorization 65537) ∣ 2 * n := by
      rw [← hbal]
      have hpr := Finset.prod_dvd_prod_of_subset ({5, 65537} : Finset ℕ) n.primeFactors
        (fun q => 1 + q ^ n.factorization q) hsub
      rw [Finset.prod_pair (by decide : (5 : ℕ) ≠ 65537), f5, pow_one] at hpr
      exact hpr
    have h9 : 3 ^ 2 ∣ 2 * n := by rw [pow_two]; exact (mul_dvd_mul (by decide : 3 ∣ 1 + 5) h3shift).trans hpair
    have hle := (Nat.factorization_le_iff_dvd (by decide : 3 ^ 2 ≠ 0)
      (Nat.mul_ne_zero (by decide) hpos.ne')).mpr h9 3
    rw [Nat.prime_three.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 2),
      zero_add, f3] at hle
    exact absurd hle (by decide)
  have h4dvd : 4 ∣ n.factorization 65537 := by
    by_contra hnot4
    have hm4 : n.factorization 65537 % 4 = 2 := by obtain ⟨k, hk⟩ := h2dvd; omega
    have h5shift : 5 ∣ 1 + 65537 ^ n.factorization 65537 := by
      have hd : 65537 ^ 2 + 1 ∣ 1 + 65537 ^ n.factorization 65537 := pow_add_one_dvd_of_mod (d := 2) hm4
      exact (by decide : 5 ∣ 65537 ^ 2 + 1).trans hd
    have hsub : ({19, 65537} : Finset ℕ) ⊆ n.primeFactors := by
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> assumption
    have hpair : (1 + 19) * (1 + 65537 ^ n.factorization 65537) ∣ 2 * n := by
      rw [← hbal]
      have hpr := Finset.prod_dvd_prod_of_subset ({19, 65537} : Finset ℕ) n.primeFactors
        (fun q => 1 + q ^ n.factorization q) hsub
      rw [Finset.prod_pair (by decide : (19 : ℕ) ≠ 65537), f19, pow_one] at hpr
      exact hpr
    have h25 : 5 ^ 2 ∣ 2 * n := by rw [pow_two]; exact (mul_dvd_mul (by decide : 5 ∣ 1 + 19) h5shift).trans hpair
    have hle := (Nat.factorization_le_iff_dvd (by decide : 5 ^ 2 ≠ 0)
      (Nat.mul_ne_zero (by decide) hpos.ne')).mpr h25 5
    rw [Nat.prime_five.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_eq_of_ne (by decide : (5 : ℕ) ≠ 2),
      zero_add, f5] at hle
    exact absurd hle (by decide)
  have h8dvd : 8 ∣ n.factorization 65537 := by
    by_contra hnot8
    have hm8 : n.factorization 65537 % 8 = 4 := by obtain ⟨k, hk⟩ := h4dvd; omega
    have h17d : 17 ∣ 65537 ^ 4 + 1 := Nat.dvd_of_mod_eq_zero (by
      simp [Nat.add_mod, Nat.pow_mod])
    have h17n : 17 ∣ n :=
      ((by decide : Nat.Prime 17).dvd_mul.mp
        ((h17d.trans (pow_add_one_dvd_of_mod (d := 4) hm8)).trans h65shift)).resolve_left (by decide)
    exact not_dvd_of_lt_2100_mod3_eq2 hpos hSz2 honly5 (by decide) (by decide) (by decide) (by decide) (by decide) h17n
  by_contra hnot16
  have hm16 : n.factorization 65537 % 16 = 8 := by obtain ⟨k, hk⟩ := h8dvd; omega
  have h257d : 257 ∣ 65537 ^ 8 + 1 := Nat.dvd_of_mod_eq_zero (by
    simp [Nat.add_mod, Nat.pow_mod])
  have h257p : Nat.Prime 257 := by norm_num
  have h257n : 257 ∣ n :=
    (h257p.dvd_mul.mp
      ((h257d.trans (pow_add_one_dvd_of_mod (d := 8) hm16)).trans h65shift)).resolve_left (by decide)
  exact not_dvd_of_lt_2100_mod3_eq2 hpos hSz2 honly5 h257p (by decide) (by decide) (by decide) (by decide) h257n

lemma a_mod64_dichotomy {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hSz2 : ∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z)
    (hSprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (ha16 : 16 ≤ padicValNat 2 n) (h16 : 16 ∣ padicValNat 2 n)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h19 : 19 ∣ n)
    (honly5 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) :
    (padicValNat 2 n % 32 = 16 ∧ 65537 ∈ S ∧ S.card ≤ 121 ∧ 16 ∣ n.factorization 65537) ∨
    (64 ≤ padicValNat 2 n ∧ 64 ∣ padicValNat 2 n ∧
      ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 128 = 1) := by
  have hpos : 0 < n := hn.2
  have h2fac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hseed : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2.prod_eq_two_mul_up hn, add_comm, ← h2fac]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  by_cases hm32 : padicValNat 2 n % 32 = 16
  · left
    have h65537p : Nat.Prime 65537 := by norm_num
    have h65537s : 65537 ∣ 2 ^ padicValNat 2 n + 1 := by
      simpa using fermat_dvd_of_mod (d := 16) hm32
    have h65537n : 65537 ∣ n := (h65537p.dvd_mul.mp (h65537s.trans hseed)).resolve_left (by decide)
    have h65537mem : 65537 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h65537p, h65537n, hpos.ne'⟩
    have h65537S : 65537 ∈ S := by
      by_contra hnot
      have hmod1 := honly5 65537 h65537mem (by decide) (by decide) (by decide) hnot
      omega
    exact ⟨hm32, h65537S, card_le_121_of_65537 hSz2 hSprod h65537S,
      sixteen_dvd_exp_65537 hn hS hSz2 h3 h5 h19 honly5 h65537S⟩
  · right
    have h32 : 32 ∣ padicValNat 2 n := by obtain ⟨k, hk⟩ := h16; exact Nat.dvd_of_mod_eq_zero (by omega)
    have hnot64_32 : padicValNat 2 n % 64 ≠ 32 := by
      intro hm64
      have h641p : Nat.Prime 641 := by norm_num
      have h641d : 641 ∣ 2 ^ 32 + 1 := by decide
      have h641n : 641 ∣ n :=
        (h641p.dvd_mul.mp ((h641d.trans (fermat_dvd_of_mod (d := 32) hm64)).trans hseed)).resolve_left (by decide)
      exact not_dvd_of_lt_2100_mod3_eq2 hpos hSz2 honly5 h641p (by decide) (by decide) (by decide) (by decide) h641n
    have h64 : 64 ∣ padicValNat 2 n := by obtain ⟨k, hk⟩ := h32; exact Nat.dvd_of_mod_eq_zero (by omega)
    have ha64 : 64 ≤ padicValNat 2 n := by obtain ⟨k, hk⟩ := h64; omega
    have hq128 : ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 128 = 1 :=
      fun q hq hd => mod_pow2_of_dvd_two_pow_add_one (t := 6) hq (by omega) h64 hd
    exact ⟨ha64, h64, hq128⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2.H1 := by
  rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩ ⟨A₃, hA₃⟩ ⟨A₄, hA₄⟩
  refine ⟨max A₁ (max A₂ (max A₃ A₄)), ?_⟩
  intro n hn hnsq S hS hSz hSprod ha16 h16 h3 h5 h7 h19 hnot13 honly5 hcore
  have hSz2 := mem_S_ge_2100 hSz hSprod
  rcases a_mod64_dichotomy hn hS hSz2 hSprod ha16 h16 h3 h5 h19 honly5 with
    ⟨hm32, h65S, hcard121, he16⟩ | ⟨ha64, h64, hq128⟩
  · rcases hcore with ⟨z, hzS, h7z⟩ | ⟨z, hzS, h19z⟩
    · obtain ⟨hodd, hge3, hz1⟩ := odd_core_of_dvd_seven hn hS hzS h7z
      exact (hA₁ n hn hnsq S hS hSz2 hSprod hm32 h65S hcard121 he16 h3 h5 h7 h19 hnot13 honly5
        ⟨z, hzS, hodd, hge3, hz1, h7z⟩).trans (le_max_left _ _)
    · obtain ⟨hodd, hge3, hz1⟩ := odd_core_of_dvd_nineteen hn hS hzS h19z
      exact (hA₃ n hn hnsq S hS hSz2 hSprod hm32 h65S hcard121 he16 h3 h5 h7 h19 hnot13 honly5
        ⟨z, hzS, hodd, hge3, hz1, h19z⟩).trans
        (((le_max_left A₃ A₄).trans (le_max_right A₂ _)).trans (le_max_right A₁ _))
  · rcases hcore with ⟨z, hzS, h7z⟩ | ⟨z, hzS, h19z⟩
    · obtain ⟨hodd, hge3, hz1⟩ := odd_core_of_dvd_seven hn hS hzS h7z
      exact (hA₂ n hn hnsq S hS hSz2 hSprod ha64 h64 hq128 h3 h5 h7 h19 hnot13 honly5
        ⟨z, hzS, hodd, hge3, hz1, h7z⟩).trans ((le_max_left A₂ _).trans (le_max_right A₁ _))
    · obtain ⟨hodd, hge3, hz1⟩ := odd_core_of_dvd_nineteen hn hS hzS h19z
      exact (hA₄ n hn hnsq S hS hSz2 hSprod ha64 h64 hq128 h3 h5 h7 h19 hnot13 honly5
        ⟨z, hzS, hodd, hge3, hz1, h19z⟩).trans
        (((le_max_right A₃ A₄).trans (le_max_right A₂ _)).trans (le_max_right A₁ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R2
