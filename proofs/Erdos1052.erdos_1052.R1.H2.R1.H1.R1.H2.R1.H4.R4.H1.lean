import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R4

/-!
# Direct proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R4.H1

Proves unconditionally that `padicValNat 2 n <= 16` for every unitary perfect number `n`
whose unique repeated odd prime `z` satisfies `7 <= z` and whose 2-adic valuation `a = padicValNat 2 n`
is odd.

When `a` is odd, `3 | 2^a + 1`, so `3` divides no `q + 1` for `q in P`, which also forces `5 notin P`
and `5` divides no `q + 1` for `q in P`. The sharpened Graham-tree weight bound `kill_small_b3`
(combining Mersenne bounds with peeled z-leaf box bounds) then forces a strict contradiction `< 2`
for every `17 <= a` and every prime `7 <= z`.
-/

namespace OMA.P_Erdos1052_H2_R1_H4_R4_H1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts master_gen B_anti one_add_le_B
  mersenne_bound two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq
  prime_dvd_prime_pow kernel_balance_one one_add_pow_dvd_of_odd_mul)
open scoped BigOperators

theorem tpd {d m : ℕ} (h : m % (2 * d) = d) : 2 ^ d + 1 ∣ 2 ^ m + 1 := by
  have := one_add_pow_dvd_of_odd_mul (z := 2) h
  rwa [add_comm 1 (2 ^ d), add_comm 1 (2 ^ m)] at this

theorem one_le_prod_rat {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℚ)
    (h : ∀ x ∈ s, 1 ≤ f x) : 1 ≤ ∏ x ∈ s, f x := by
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := h a (Finset.mem_insert_self a t)
    have h2 := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    nlinarith

theorem prod_subset_one_le {α : Type*} [DecidableEq α] {S T : Finset α} {f : α → ℚ}
    (hST : S ⊆ T) (h0 : ∀ x ∈ S, 0 ≤ f x) (h1 : ∀ x ∈ T, 1 ≤ f x) :
    ∏ x ∈ S, f x ≤ ∏ x ∈ T, f x := by
  rw [← Finset.prod_sdiff hST]
  have hsd : 1 ≤ ∏ x ∈ T \ S, f x :=
    one_le_prod_rat (T \ S) f fun x hx => h1 x (Finset.mem_sdiff.mp hx).1
  have hS : 0 ≤ ∏ x ∈ S, f x := Finset.prod_nonneg h0
  nlinarith

theorem far_step {c N p : ℕ} {wp bc : ℚ} (hN : 2 ≤ N) (hNp : N ≤ p)
    (hwp : wp ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hbc : (1 + 1 / (c : ℚ)) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ≤ bc) :
    (1 + 1 / (c : ℚ)) * wp ≤ bc :=
  (mul_le_mul_of_nonneg_left (hwp.trans (B_anti hN hNp)) (by positivity)).trans hbc

theorem close_17 {m : ℕ} {KK R : ℚ} (hm : 17 ≤ m)
    (hmain : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * KK * R) (hKK : 0 ≤ KK) (hR : 0 ≤ R)
    (hnum : (1 + 1 / (2 : ℚ) ^ 17) * KK * R < 2) : False := by
  have hpow : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 17 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have h1 : (1 + 1 / (2 : ℚ) ^ m) * KK * R ≤ (1 + 1 / (2 : ℚ) ^ 17) * KK * R :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hKK) hR
  linarith

theorem prod_range_two_pow (K : ℕ) : ∀ (M : ℚ), 3 ≤ M →
    ∏ k ∈ Finset.range K, ((2 : ℚ) ^ k * M) / ((2 : ℚ) ^ k * M - 1) ≤ M / (M - 2) := by
  induction K with
  | zero =>
    intro M hM; simp only [Finset.prod_range_zero]; rw [le_div_iff₀ (by linarith)]; linarith
  | succ K ih =>
    intro M hM
    rw [Finset.prod_range_succ']; simp only [pow_zero, one_mul]
    have hstep : ∏ k ∈ Finset.range K, ((2 : ℚ) ^ (k + 1) * M) / ((2 : ℚ) ^ (k + 1) * M - 1) =
        ∏ k ∈ Finset.range K, ((2 : ℚ) ^ k * (2 * M)) / ((2 : ℚ) ^ k * (2 * M) - 1) := by
      refine Finset.prod_congr rfl fun k _ => by ring
    rw [hstep]
    have hih := ih (2 * M) (by linarith)
    have h1 : (2 * M) / (2 * M - 2) = M / (M - 1) := by field_simp
    rw [h1] at hih
    have hmul : (∏ k ∈ Finset.range K, ((2 : ℚ) ^ k * (2 * M)) / ((2 : ℚ) ^ k * (2 * M) - 1)) *
        (M / (M - 1)) ≤ (M / (M - 1)) * (M / (M - 1)) :=
      mul_le_mul_of_nonneg_right hih (div_nonneg (by linarith) (by linarith))
    have hsq : (M / (M - 1)) * (M / (M - 1)) ≤ M / (M - 2) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]; nlinarith
    exact hmul.trans hsq

theorem prod_range_pow_bound (J : ℕ) {z : ℚ} (hz : 7 ≤ z) : ∀ (M : ℚ), 7 ≤ M →
    ∏ j ∈ Finset.range J, (z ^ j * M) / (z ^ j * M - 2) ≤ M / (M - 3) := by
  induction J with
  | zero =>
    intro M hM; simp only [Finset.prod_range_zero]; rw [le_div_iff₀ (by linarith)]; linarith
  | succ J ih =>
    intro M hM
    rw [Finset.prod_range_succ']; simp only [pow_zero, one_mul]
    have hstep : ∏ j ∈ Finset.range J, (z ^ (j + 1) * M) / (z ^ (j + 1) * M - 2) =
        ∏ j ∈ Finset.range J, (z ^ j * (z * M)) / (z ^ j * (z * M) - 2) := by
      refine Finset.prod_congr rfl fun j _ => by ring
    rw [hstep]
    have hih := ih (z * M) (by nlinarith)
    have hmul : (∏ j ∈ Finset.range J, (z ^ j * (z * M)) / (z ^ j * (z * M) - 2)) *
        (M / (M - 2)) ≤ ((z * M) / (z * M - 3)) * (M / (M - 2)) :=
      mul_le_mul_of_nonneg_right hih (div_nonneg (by linarith) (by linarith))
    have hstep2 : ((z * M) / (z * M - 3)) * (M / (M - 2)) ≤ M / (M - 3) := by
      have hzM : 49 ≤ z * M := by nlinarith
      rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
      have hdiff : M * ((z * M - 3) * (M - 2)) - z * M * M * (M - 3) =
          (z - 3) * M * M + 6 * M := by ring
      have hpos : 0 ≤ (z - 3) * M * M + 6 * M := by
        nlinarith [mul_nonneg (show 0 ≤ z - 3 by linarith) (sq_nonneg M)]
      linarith
    exact hmul.trans hstep2

theorem one_le_div_sub_one {X : ℚ} (hX : 2 ≤ X) : 1 ≤ X / (X - 1) := by
  rw [le_div_iff₀ (by linarith)]; linarith

theorem B_eq_half_ratio {q X : ℕ} (hX : 2 ≤ X) (heq : q + 1 = 2 * X) :
    ((q : ℚ) + 1) / ((q : ℚ) - 1) = (X : ℚ) / ((X : ℚ) - 1) := by
  have hq : (q : ℚ) = 2 * (X : ℚ) - 1 := by
    have : (q : ℚ) + 1 = 2 * (X : ℚ) := by exact_mod_cast heq
    linarith
  have hX2 : (2 : ℚ) ≤ X := by exact_mod_cast hX
  rw [hq]
  field_simp [show (2 * (X : ℚ) - 1 - 1) ≠ 0 by linarith, show ((X : ℚ) - 1) ≠ 0 by linarith]
  ring

theorem zleaf_box_bound {z k0 j0 : ℕ} (hz : z.Prime) (hz7 : 7 ≤ z) (hk0 : 1 ≤ k0) (hj0 : 1 ≤ j0)
    (S : Finset ℕ) (β : ℕ → ℚ)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hform : ∀ q ∈ S, ∃ k j, k0 ≤ k ∧ j0 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) :
    ∏ q ∈ S, β q ≤ ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0) / ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0 - 3) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact z.Prime := ⟨hz⟩
  let key : ℕ → ℕ × ℕ := fun q => (padicValNat 2 (q + 1) - k0, padicValNat z (q + 1) - j0)
  have hkey_prop : ∀ q ∈ S,
      q + 1 = 2 ^ (key q).1 * 2 ^ k0 * ((z ^ (key q).2) * z ^ j0) := by
    intro q hq
    obtain ⟨k, j, hk, hj, hkj⟩ := hform q hq
    have hv2 : padicValNat 2 (q + 1) = k := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp (Nat.prime_two.dvd_of_dvd_pow hd)
          omega), add_zero]
    have hvz : padicValNat z (q + 1) = j := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity),
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hd)
          omega), zero_add, padicValNat.prime_pow]
    simp only [key, hv2, hvz]
    rw [← pow_add, ← pow_add, Nat.sub_add_cancel hk, Nat.sub_add_cancel hj, hkj]
  let f : ℕ × ℕ → ℚ := fun ab =>
    ((2 : ℚ) ^ ab.1 * ((z : ℚ) ^ ab.2 * ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0))) /
      ((2 : ℚ) ^ ab.1 * ((z : ℚ) ^ ab.2 * ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0)) - 1)
  have hle_f : ∏ q ∈ S, β q ≤ ∏ q ∈ S, f (key q) := by
    refine Finset.prod_le_prod (fun q hq => (hβ q hq).1) fun q hq => ?_
    refine (hβ q hq).2.trans (le_of_eq ?_)
    have hqeq := hkey_prop q hq
    set X : ℕ := 2 ^ (key q).1 * (z ^ (key q).2 * (2 ^ (k0 - 1) * z ^ j0))
    have hq2X : q + 1 = 2 * X := by
      have hk0' : 2 ^ k0 = 2 * 2 ^ (k0 - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk0, pow_succ, mul_comm]
      rw [hqeq, hk0']; simp only [X]; ring
    have hX2 : 2 ≤ X := by
      have h1 : 1 ≤ 2 ^ (key q).1 := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 1 ≤ z ^ (key q).2 := Nat.one_le_pow _ _ (by omega)
      have h3 : 1 ≤ 2 ^ (k0 - 1) := Nat.one_le_pow _ _ (by norm_num)
      have h4 : 7 ≤ z ^ j0 := le_trans (by omega) (Nat.le_self_pow (by omega) z)
      have h34 : 7 ≤ 2 ^ (k0 - 1) * z ^ j0 := by nlinarith
      have h234 : 7 ≤ z ^ (key q).2 * (2 ^ (k0 - 1) * z ^ j0) := by nlinarith
      simp only [X]; nlinarith
    rw [B_eq_half_ratio hX2 hq2X]
    simp only [f, X]; push_cast; ring
  have hinj : Set.InjOn key S := by
    intro q1 hq1 q2 hq2 heq
    have h1 := hkey_prop q1 hq1; have h2 := hkey_prop q2 hq2; rw [heq] at h1; omega
  set K : ℕ := S.sup (fun q => (key q).1) + 1
  set J : ℕ := S.sup (fun q => (key q).2) + 1
  have himg_sub : S.image key ⊆ Finset.range K ×ˢ Finset.range J := by
    intro ab hab; obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hab
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
    · exact Nat.lt_succ_of_le (Finset.le_sup (f := fun q => (key q).1) hqS)
    · exact Nat.lt_succ_of_le (Finset.le_sup (f := fun q => (key q).2) hqS)
  have hf_ge1 : ∀ ab ∈ Finset.range K ×ˢ Finset.range J, 1 ≤ f ab := by
    intro ab _; refine one_le_div_sub_one ?_
    have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ ab.1 := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℚ) ≤ (z : ℚ) ^ ab.2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ z))
    have h3 : (1 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) := one_le_pow₀ (by norm_num)
    have h4 : (7 : ℚ) ≤ (z : ℚ) ^ j0 := by
      have : 7 ≤ z ^ j0 := le_trans (by omega) (Nat.le_self_pow (by omega) z); exact_mod_cast this
    have h34 : (7 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0 := by nlinarith
    have h234 : (7 : ℚ) ≤ (z : ℚ) ^ ab.2 * ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0) := by nlinarith
    nlinarith
  have h1 : ∏ q ∈ S, f (key q) = ∏ ab ∈ S.image key, f ab := (Finset.prod_image hinj).symm
  have h2 : ∏ ab ∈ S.image key, f ab ≤ ∏ ab ∈ Finset.range K ×ˢ Finset.range J, f ab :=
    prod_subset_one_le himg_sub (fun ab hab => zero_le_one.trans (hf_ge1 ab (himg_sub hab))) hf_ge1
  rw [Finset.prod_product_right] at h2
  have h3 : ∏ b ∈ Finset.range J, ∏ a ∈ Finset.range K, f (a, b) ≤
      ∏ b ∈ Finset.range J,
        ((z : ℚ) ^ b * ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0)) /
          ((z : ℚ) ^ b * ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0) - 2) := by
    refine Finset.prod_le_prod (fun b hb => Finset.prod_nonneg fun a ha => ?_) fun b _ => ?_
    · exact zero_le_one.trans (hf_ge1 (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩))
    · have hM3 : (3 : ℚ) ≤ (z : ℚ) ^ b * ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0) := by
        have hb : (1 : ℚ) ≤ (z : ℚ) ^ b := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ z))
        have hk : (1 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) := one_le_pow₀ (by norm_num)
        have hj : (7 : ℚ) ≤ (z : ℚ) ^ j0 := by
          have : 7 ≤ z ^ j0 := le_trans (by omega) (Nat.le_self_pow (by omega) z); exact_mod_cast this
        have hkj : (7 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0 := by nlinarith
        nlinarith
      exact prod_range_two_pow K _ hM3
  have hM7 : (7 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0 := by
    have hk : (1 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) := one_le_pow₀ (by norm_num)
    have hj : (7 : ℚ) ≤ (z : ℚ) ^ j0 := by
      have : 7 ≤ z ^ j0 := le_trans (by omega) (Nat.le_self_pow (by omega) z); exact_mod_cast this
    nlinarith
  have h4 := prod_range_pow_bound J (z := (z : ℚ)) (by exact_mod_cast hz7) _ hM7
  exact hle_f.trans (h1.le.trans (h2.trans (h3.trans h4)))

theorem zleaf_fixed_j_bound {z k0 j : ℕ} (hz : z.Prime) (hz7 : 7 ≤ z) (hk0 : 1 ≤ k0) (hj : 1 ≤ j)
    (S : Finset ℕ) (β : ℕ → ℚ)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hform : ∀ q ∈ S, ∃ k, k0 ≤ k ∧ q + 1 = 2 ^ k * z ^ j) :
    ∏ q ∈ S, β q ≤ ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j) / ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j - 2) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let key : ℕ → ℕ := fun q => padicValNat 2 (q + 1) - k0
  have hkey_prop : ∀ q ∈ S, q + 1 = 2 ^ (key q) * 2 ^ k0 * z ^ j := by
    intro q hq; obtain ⟨k, hk, hkj⟩ := hform q hq
    have hv2 : padicValNat 2 (q + 1) = k := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp (Nat.prime_two.dvd_of_dvd_pow hd)
          omega), add_zero]
    simp only [key, hv2]; rw [← pow_add, Nat.sub_add_cancel hk, hkj]
  let f : ℕ → ℚ := fun a =>
    ((2 : ℚ) ^ a * ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j)) /
      ((2 : ℚ) ^ a * ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j) - 1)
  have hle_f : ∏ q ∈ S, β q ≤ ∏ q ∈ S, f (key q) := by
    refine Finset.prod_le_prod (fun q hq => (hβ q hq).1) fun q hq => ?_
    refine (hβ q hq).2.trans (le_of_eq ?_)
    have hqeq := hkey_prop q hq
    set X : ℕ := 2 ^ (key q) * (2 ^ (k0 - 1) * z ^ j)
    have hq2X : q + 1 = 2 * X := by
      have hk0' : 2 ^ k0 = 2 * 2 ^ (k0 - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk0, pow_succ, mul_comm]
      rw [hqeq, hk0']; simp only [X]; ring
    have hX2 : 2 ≤ X := by
      have h1 : 1 ≤ 2 ^ (key q) := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 1 ≤ 2 ^ (k0 - 1) := Nat.one_le_pow _ _ (by norm_num)
      have h3 : 7 ≤ z ^ j := le_trans (by omega) (Nat.le_self_pow (by omega) z)
      have h23 : 7 ≤ 2 ^ (k0 - 1) * z ^ j := by nlinarith
      simp only [X]; nlinarith
    rw [B_eq_half_ratio hX2 hq2X]; simp only [f, X]; push_cast; ring
  have hinj : Set.InjOn key S := by
    intro q1 hq1 q2 hq2 heq
    have h1 := hkey_prop q1 hq1; have h2 := hkey_prop q2 hq2; rw [heq] at h1; omega
  set K : ℕ := S.sup key + 1
  have himg_sub : S.image key ⊆ Finset.range K := by
    intro a ha; obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := key) hqS))
  have hf_ge1 : ∀ a ∈ Finset.range K, 1 ≤ f a := by
    intro a _; refine one_le_div_sub_one ?_
    have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ a := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) := one_le_pow₀ (by norm_num)
    have h3 : (7 : ℚ) ≤ (z : ℚ) ^ j := by
      have : 7 ≤ z ^ j := le_trans (by omega) (Nat.le_self_pow (by omega) z); exact_mod_cast this
    have h23 : (7 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j := by nlinarith
    nlinarith
  have h1 : ∏ q ∈ S, f (key q) = ∏ a ∈ S.image key, f a := (Finset.prod_image hinj).symm
  have h2 : ∏ a ∈ S.image key, f a ≤ ∏ a ∈ Finset.range K, f a :=
    prod_subset_one_le himg_sub (fun a ha => zero_le_one.trans (hf_ge1 a (himg_sub ha))) hf_ge1
  have hM3 : (3 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j := by
    have h2' : (1 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) := one_le_pow₀ (by norm_num)
    have h3 : (7 : ℚ) ≤ (z : ℚ) ^ j := by
      have : 7 ≤ z ^ j := le_trans (by omega) (Nat.le_self_pow (by omega) z); exact_mod_cast this
    nlinarith
  exact hle_f.trans (h1.le.trans (h2.trans (prod_range_two_pow K _ hM3)))

theorem zleaf_peel_bound {z : ℕ} (hz : z.Prime) (hz7 : 7 ≤ z)
    (S : Finset ℕ) (β : ℕ → ℚ) (M_small : ℚ)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hform : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j)
    (hsmall : ∏ q ∈ S.filter (fun q => padicValNat z (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 4), β q ≤ M_small)
    (hM_nonneg : 0 ≤ M_small) :
    ∏ q ∈ S, β q ≤ M_small * (((16 * (z : ℚ)) / (16 * (z : ℚ) - 2)) * (((z : ℚ) ^ 2) / ((z : ℚ) ^ 2 - 3))) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact z.Prime := ⟨hz⟩
  have hv_pair : ∀ q ∈ S, 1 ≤ padicValNat 2 (q + 1) ∧ 1 ≤ padicValNat z (q + 1) ∧
      q + 1 = 2 ^ padicValNat 2 (q + 1) * z ^ padicValNat z (q + 1) := by
    intro q hq; obtain ⟨k, j, hk, hj, hkj⟩ := hform q hq
    have hv2 : padicValNat 2 (q + 1) = k := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp (Nat.prime_two.dvd_of_dvd_pow hd); omega),
        add_zero]
    have hvz : padicValNat z (q + 1) = j := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity),
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hd); omega),
        zero_add, padicValNat.prime_pow]
    exact ⟨hv2 ▸ hk, hvz ▸ hj, by rwa [hv2, hvz]⟩
  set S_j1 := S.filter (fun q => padicValNat z (q + 1) = 1)
  set S_j2 := S.filter (fun q => ¬ padicValNat z (q + 1) = 1)
  set S_lo := S_j1.filter (fun q => padicValNat 2 (q + 1) ≤ 4)
  set S_hi := S_j1.filter (fun q => ¬ padicValNat 2 (q + 1) ≤ 4)
  have hlo_eq : S_lo = S.filter (fun q => padicValNat z (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 4) := by
    ext q; simp only [S_lo, S_j1, Finset.mem_filter]; tauto
  have hlo : ∏ q ∈ S_lo, β q ≤ M_small := hlo_eq ▸ hsmall
  have hhi : ∏ q ∈ S_hi, β q ≤ (16 * (z : ℚ)) / (16 * (z : ℚ) - 2) := by
    have h := zleaf_fixed_j_bound hz hz7 (k0 := 5) (j := 1) (by norm_num) (by norm_num) S_hi β
      (fun q hq => hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => by
        have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1
        obtain ⟨_, _, hkj⟩ := hv_pair q h2.1
        exact ⟨padicValNat 2 (q + 1), by omega, by rw [h2.2] at hkj; exact hkj⟩)
    simpa [show ((2 : ℚ) ^ (5 - 1)) = 16 by norm_num] using h
  have hj2 : ∏ q ∈ S_j2, β q ≤ ((z : ℚ) ^ 2) / ((z : ℚ) ^ 2 - 3) := by
    have h := zleaf_box_bound hz hz7 (k0 := 1) (j0 := 2) (by norm_num) (by norm_num) S_j2 β
      (fun q hq => hβ q (Finset.mem_filter.mp hq).1)
      (fun q hq => by
        have h1 := Finset.mem_filter.mp hq; obtain ⟨hk1, hj1, hkj⟩ := hv_pair q h1.1
        exact ⟨padicValNat 2 (q + 1), padicValNat z (q + 1), hk1, by omega, hkj⟩)
    simpa using h
  have hz7q : (7 : ℚ) ≤ z := by exact_mod_cast hz7
  have h2_nn : 0 ≤ ∏ q ∈ S_hi, β q :=
    Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
  have h3_nn : 0 ≤ ∏ q ∈ S_j2, β q :=
    Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1
  have hhi_nn : 0 ≤ (16 * (z : ℚ)) / (16 * (z : ℚ) - 2) := div_nonneg (by linarith) (by linarith)
  have hprod1 := mul_le_mul hlo hhi h2_nn hM_nonneg
  have hprod2 := mul_le_mul hprod1 hj2 h3_nn (mul_nonneg hM_nonneg hhi_nn)
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun q => padicValNat z (q + 1) = 1) β,
    ← Finset.prod_filter_mul_prod_filter_not S_j1 (fun q => padicValNat 2 (q + 1) ≤ 4) β]
  linarith

theorem zleaf_form {z : ℕ} {P L : Finset ℕ} (hz : z.Prime) (hz7 : 7 ≤ z)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hLP : L ⊆ P)
    (hleafz : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = z) :
    ∀ q ∈ L.filter (fun x => z ∣ x + 1), ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j := by
  intro q hq; obtain ⟨hqL, hqz⟩ := Finset.mem_filter.mp hq
  obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := q + 1) (z := z) (by omega)
    (hleafz q hqL)
  have hk1 : 1 ≤ k := by
    by_contra h0; have hk0 : k = 0 := by omega
    have hodd : Odd q := (hP q (hLP hqL)).1.odd_of_ne_two (hP q (hLP hqL)).2
    have hzo : Odd (z ^ j) := Odd.pow (hz.odd_of_ne_two (by omega))
    rw [hk0, pow_zero, one_mul] at hkj; rw [← hkj] at hzo
    rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
  have hj1 : 1 ≤ j := by
    by_contra h0; have hj0 : j = 0 := by omega
    rw [hj0, pow_zero, mul_one] at hkj
    have hzd : z ∣ 2 ^ k := hkj ▸ hqz
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hzd); omega
  exact ⟨k, j, hk1, hj1, hkj⟩

-- Section 2. Kept-parent lemmas (using not (5 | p + 1)).


theorem nx7_no35 {p : ℕ} (hp : p.Prime) (hd : 7 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) :
    p = 13 ∨ 97 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 14 := by omega
  obtain rfl : p = 7 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h5 (by decide))

theorem nx7_no13 {p : ℕ} (hp : p.Prime) (h13 : p ≠ 13) (hd : 7 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) (h49 : ¬ 49 ∣ p + 1) : 181 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 26 := by omega
  obtain rfl : p = 7 * k - 1 := by omega
  interval_cases k <;>
    first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h5 (by decide)) | (exact h49 (by decide))

theorem nx13_no357 {p : ℕ} (hp : p.Prime) (hd : 13 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) : p = 103 ∨ 337 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 26 := by omega
  obtain rfl : p = 13 * k - 1 := by omega
  interval_cases k <;>
    first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h5 (by decide)) | (exact h7 (by decide))

theorem nx103_no35 {p : ℕ} (hp : p.Prime) (hd : 103 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) :
    p = 823 ∨ 2059 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 20 := by omega
  obtain rfl : p = 103 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h5 (by decide))

theorem nx823_no35 {p : ℕ} (hp : p.Prime) (hd : 823 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) :
    21397 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 26 := by omega
  obtain rfl : p = 823 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h5 (by decide))

theorem nx31_no35 {p : ℕ} (hp : p.Prime) (hd : 31 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) :
    p = 61 ∨ 433 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 14 := by omega
  obtain rfl : p = 31 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h5 (by decide))

theorem nx61_487 {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) :
    487 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 8 := by omega
  obtain rfl : p = 61 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h5 (by decide))

theorem nx61_deep {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1)
    (h7 : ¬ 7 ∣ p + 1) : p = 487 ∨ 1219 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 20 := by omega
  obtain rfl : p = 61 * k - 1 := by omega
  interval_cases k <;>
    first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h5 (by decide)) | (exact h7 (by decide))

theorem nx487_no35 {p : ℕ} (hp : p.Prime) (hd : 487 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) :
    9739 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 20 := by omega
  obtain rfl : p = 487 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h5 (by decide))

theorem nx127_no35 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) :
    1777 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 14 := by omega
  obtain rfl : p = 127 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h5 (by decide))

-- Section 3. Uniform elimination of (3 closed) and (p != z, 257 <= p closed unique child of 3).


theorem kill_small_b3 {m z e : ℕ} {P : Finset ℕ} (hz : z.Prime) (hz7 : 7 ≤ z) (he : 2 ≤ e)
    (hm : 17 ≤ m) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : z ∉ P)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (h5cl : ∀ p ∈ P, ¬ 5 ∣ p + 1)
    (h3src : (∀ q ∈ P, ¬ 3 ∣ q + 1) ∨
      ∃ pf ∈ P, 257 ≤ pf ∧ (∀ q ∈ P, 3 ∣ q + 1 → q = pf) ∧ (∀ q ∈ P, ¬ pf ∣ q + 1)) : False := by
  have hK0 : 0 < z ^ e := pow_pos hz.pos e
  have hKK : (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) ≤ 1 + 1 / (z : ℚ) ^ 2 := by
    have hle : (z : ℚ) ^ 2 ≤ (z : ℚ) ^ e := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ z)) he
    have hdiv : 1 / (z : ℚ) ^ e ≤ 1 / (z : ℚ) ^ 2 := one_div_le_one_div_of_le (by positivity) hle
    have hsplit : (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) = 1 + 1 / (z : ℚ) ^ e := by
      push_cast; field_simp; ring
    linarith
  -- Choose optional closed child pf (or 0 when 3 is closed).
  obtain ⟨pf, hpf_spec⟩ : ∃ pf : ℕ,
      (pf = 0 ∧ ∀ q ∈ P, ¬ 3 ∣ q + 1) ∨
      (257 ≤ pf ∧ (∀ q ∈ P, 3 ∣ q + 1 → q = pf) ∧ (∀ q ∈ P, ¬ pf ∣ q + 1)) := by
    rcases h3src with hcl | ⟨pf, _, hge, hu, hcl⟩
    · exact ⟨0, Or.inl ⟨rfl, hcl⟩⟩
    · exact ⟨pf, Or.inr ⟨hge, hu, hcl⟩⟩
  let b3 : ℚ := (4 / 3) * (258 / 257)
  let b103 : ℚ := (104 / 103) * (824 / 822)
  let b13 : ℚ := (14 / 13) * b103
  let b7 : ℚ := (8 / 7) * b13
  let b61 : ℚ := (62 / 61) * (488 / 486)
  let b31 : ℚ := (32 / 31) * b61
  let b127 : ℚ := (128 / 127) * (1778 / 1776)
  let β : ℕ → ℚ := fun x =>
    if x = 3 then b3
    else if x = 31 then b31
    else if x = 61 then b61
    else if x = 127 then b127
    else if z ≠ 7 ∧ x = 7 then b7
    else if z ≠ 7 ∧ x = 13 then b13
    else if z ≠ 7 ∧ x = 103 then b103
    else if pf ≠ 0 ∧ x = pf then 1 + 1 / (x : ℚ)
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hpf_ne_small : pf ≠ 0 → pf ≠ 3 ∧ pf ≠ 31 ∧ pf ≠ 61 ∧ pf ≠ 127 ∧ pf ≠ 7 ∧ pf ≠ 13 ∧ pf ≠ 103 := by
    intro hne
    rcases hpf_spec with ⟨h0, _⟩ | ⟨hge, _, _⟩
    · exact absurd h0 hne
    · omega
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; simp only [β]; norm_num [b3]
    by_cases e31 : p = 31; · subst e31; simp only [β]; norm_num [b31, b61]
    by_cases e61 : p = 61; · subst e61; simp only [β]; norm_num [b61]
    by_cases e127 : p = 127; · subst e127; simp only [β]; norm_num [b127]
    by_cases e7 : z ≠ 7 ∧ p = 7
    · rcases e7 with ⟨ez7, rfl⟩; rw [show β 7 = b7 by simp [β, ez7]]; norm_num [b7, b13, b103]
    by_cases e13 : z ≠ 7 ∧ p = 13
    · rcases e13 with ⟨ez7, rfl⟩; rw [show β 13 = b13 by simp [β, ez7]]; norm_num [b13, b103]
    by_cases e103 : z ≠ 7 ∧ p = 103
    · rcases e103 with ⟨ez7, rfl⟩; rw [show β 103 = b103 by simp [β, ez7]]; norm_num [b103]
    by_cases epf : pf ≠ 0 ∧ p = pf
    · rcases epf with ⟨hpf0, hpeq⟩; subst p
      have hne := hpf_ne_small hpf0
      have hβpf : β pf = 1 + 1 / (pf : ℚ) := by simp [β, hpf0, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2]
      rw [hβpf]; exact ⟨le_refl _, one_add_le_B (hP pf hp).1.two_le⟩
    simp only [β, if_neg e3, if_neg e31, if_neg e61, if_neg e127, if_neg e7, if_neg e13, if_neg e103, if_neg epf]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4β : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hmin hne
    have hpp := (hP p hp).1; have hwp := (hBd p hp).2; have h5p := h5cl p hp
    have hcases : c = 3 ∨ c = 31 ∨ c = 61 ∨ c = 127 ∨ (z ≠ 7 ∧ (c = 7 ∨ c = 13 ∨ c = 103)) ∨ (pf ≠ 0 ∧ c = pf) := by
      by_contra hcon; push Not at hcon
      obtain ⟨c3, c31, c61, c127, cz, cpf⟩ := hcon
      have h1 : ¬ (z ≠ 7 ∧ c = 7) := fun ⟨h, e⟩ => (cz h).1 e
      have h2 : ¬ (z ≠ 7 ∧ c = 13) := fun ⟨h, e⟩ => (cz h).2.1 e
      have h3 : ¬ (z ≠ 7 ∧ c = 103) := fun ⟨h, e⟩ => (cz h).2.2 e
      have h4 : ¬ (pf ≠ 0 ∧ c = pf) := fun ⟨h, e⟩ => cpf h e
      exact hne (by simp only [β, if_neg c3, if_neg c31, if_neg c61, if_neg c127, if_neg h1, if_neg h2, if_neg h3, if_neg h4])
    rcases hcases with rfl | rfl | rfl | rfl | ⟨hzne7, rfl | rfl | rfl⟩ | ⟨hpf0, hce⟩
    · rw [show β 3 = b3 by simp [β]]
      rcases hpf_spec with ⟨_, hcl⟩ | ⟨hge, hu, _⟩
      · exact absurd hd (hcl p hp)
      · have hpeq : p = pf := hu p hp hd
        subst p
        have hpf0' : pf ≠ 0 := by omega
        have hne := hpf_ne_small hpf0'
        have hβpf : β pf = 1 + 1 / (pf : ℚ) := by simp [β, hpf0', hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2]
        rw [hβpf]
        have hle : (1 : ℚ) / (pf : ℚ) ≤ 1 / 257 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hge)
        have h1 : (1 + 1 / (3 : ℚ)) * (1 + 1 / (pf : ℚ)) ≤ (1 + 1 / (3 : ℚ)) * (1 + 1 / 257) :=
          mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
        exact h1.trans (by norm_num [b3])
    · rw [show β 31 = b31 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by simp; omega) h3d; omega
      rcases nx31_no35 hpp hd h3p h5p with rfl | hfar
      · rw [show β 61 = b61 by simp [β]]; norm_num [b31, b61]
      · exact far_step (c := 31) (N := 433) (by norm_num) hfar hwp (by norm_num [b31, b61])
    · rw [show β 61 = b61 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by simp; omega) h3d; omega
      have h487 : 487 ≤ p := nx61_487 hpp hd h3p h5p
      exact far_step (c := 61) (N := 487) (by norm_num) h487 hwp (by norm_num [b61])
    · rw [show β 127 = b127 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by simp; omega) h3d; omega
      exact far_step (c := 127) (N := 1777) (by norm_num) (nx127_no35 hpp hd h3p h5p) hwp (by norm_num [b127])
    · rw [show β 7 = b7 by simp [β, hzne7]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by simp; omega) h3d; omega
      rcases nx7_no35 hpp hd h3p h5p with rfl | hfar
      · rw [show β 13 = b13 by simp [β, hzne7]]; norm_num [b7, b13, b103]
      · exact far_step (c := 7) (N := 97) (by norm_num) hfar hwp (by norm_num [b7, b13, b103])
    · rw [show β 13 = b13 by simp [β, hzne7]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by simp; omega) h3d; omega
      have h7n : ¬ 7 ∣ p + 1 := fun h7d => by
        have := hmin 7 (by norm_num) (by norm_num) (by simp [hzne7.symm]) h7d; omega
      rcases nx13_no357 hpp hd h3p h5p h7n with rfl | hfar
      · rw [show β 103 = b103 by simp [β, hzne7]]; norm_num [b13, b103]
      · exact far_step (c := 13) (N := 337) (by norm_num) hfar hwp (by norm_num [b13, b103])
    · rw [show β 103 = b103 by simp [β, hzne7]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by simp; omega) h3d; omega
      have h823 : 823 ≤ p := by rcases nx103_no35 hpp hd h3p h5p with rfl | h <;> omega
      exact far_step (c := 103) (N := 823) (by norm_num) h823 hwp (by norm_num [b103])
    · subst c
      rcases hpf_spec with ⟨h0, _⟩ | ⟨_, _, hcl⟩
      · exact absurd h0 hpf0
      · exact absurd hd (hcl p hp)
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP (prime_dvd_prime_pow hz) hK0 E β hBd h4β
  have hleafz : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = z := fun q hq c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf q hq c hc h2 hd)
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx => lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  set S := L.filter (fun x => z ∣ x + 1)
  have hSform := zleaf_form hz hz7 hP hLP hleafz
  have hβS : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    ⟨(hpos q (Finset.mem_filter.mp hq).1).le, (hBd q (hLP (Finset.mem_filter.mp hq).1)).2⟩
  have hq_no35 : ∀ q ∈ S, ¬ 3 ∣ q + 1 ∧ ¬ 5 ∣ q + 1 := by
    intro q hq; have hqL := (Finset.mem_filter.mp hq).1
    exact ⟨fun hd => by have := hleafz q hqL 3 Nat.prime_three (by norm_num) hd; omega,
      fun hd => by have := hleafz q hqL 5 Nat.prime_five (by norm_num) hd; omega⟩
  have hmain1 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (1 + 1 / (z : ℚ) ^ 2) * ∏ x ∈ L, β x := by
    have hprod_nn : 0 ≤ ∏ x ∈ L, β x := Finset.prod_nonneg fun x hx => (hpos x hx).le
    exact hmain.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKK (by positivity)) hprod_nn)
  by_cases hz7eq : z = 7
  · subst hz7eq
    let β' : ℕ → ℚ := fun x => if x = 7 then 1 else β x
    have hM : ∏ x ∈ L.filter (fun x => ¬ 7 ∣ x + 1), β x ≤ (b3 * b31 * b127) * (2048 / 2047) := by
      have hEq : ∏ x ∈ L.filter (fun x => ¬ 7 ∣ x + 1), β x =
          ∏ x ∈ L.filter (fun x => ¬ 7 ∣ x + 1), β' x := by
        refine Finset.prod_congr rfl fun x hx => ?_
        have hx7 : x ≠ 7 := fun he => hzP (he ▸ hLP (Finset.mem_filter.mp hx).1)
        simp [β', hx7]
      rw [hEq]
      have h := mersenne_bound β' (L.filter (fun x => ¬ 7 ∣ x + 1))
        (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1)
        (fun x hx => by
          obtain ⟨hxL, hn7⟩ := Finset.mem_filter.mp hx
          exact two_pow_of_no_odd_prime (fun c hc h2 hd => hn7 (hleafz x hxL c hc h2 hd ▸ hd)))
        (fun x hx => by
          have hxL := (Finset.mem_filter.mp hx).1
          have hx7 : x ≠ 7 := fun he => hzP (he ▸ hLP hxL)
          simp only [β', if_neg hx7]; exact ⟨hpos x hxL, (hBd x (hLP hxL)).2⟩)
        (by rw [show β' 3 = b3 by simp [β', β], show β' 7 = 1 by simp [β'],
              show β' 31 = b31 by simp [β', β], show β' 127 = b127 by simp [β', β]]
            norm_num [b3, b31, b61, b127])
      rw [show β' 3 = b3 by simp [β', β], show β' 7 = 1 by simp [β'],
        show β' 31 = b31 by simp [β', β], show β' 127 = b127 by simp [β', β]] at h
      linarith
    have hlo_sub : S.filter (fun q => padicValNat 7 (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 4) ⊆ {13} := by
      intro q hq; obtain ⟨hqS, hv7, hv2⟩ := Finset.mem_filter.mp hq
      have hqp := (hP q (hLP (Finset.mem_filter.mp hqS).1)).1
      obtain ⟨h3q, h5q⟩ := hq_no35 q hqS
      obtain ⟨k, j, hk1, hj1, hkj⟩ := hSform q hqS
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      haveI : Fact (Nat.Prime 7) := ⟨hz⟩
      have hk_eq : k = padicValNat 2 (q + 1) := by
        rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
          padicValNat.eq_zero_of_not_dvd (fun hd => by
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp (Nat.prime_two.dvd_of_dvd_pow hd); omega),
          add_zero]
      have hj_eq : j = padicValNat 7 (q + 1) := by
        rw [hkj, padicValNat.mul (by positivity) (by positivity),
          padicValNat.eq_zero_of_not_dvd (fun hd => by
            have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hd); omega),
          zero_add, padicValNat.prime_pow]
      have hk4 : k ≤ 4 := by omega
      have hj1' : j = 1 := by omega
      rw [hj1', pow_one] at hkj
      have hq_val : q = 2 ^ k * 7 - 1 := by omega
      simp only [Finset.mem_singleton]; rw [hq_val] at hqp h3q h5q ⊢
      interval_cases k <;> first | rfl | (norm_num at hqp; done) | (exact absurd (by decide) h3q) | (exact absurd (by decide) h5q)
    have hlo : ∏ q ∈ S.filter (fun q => padicValNat 7 (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 4), β q ≤ 14 / 12 := by
      have h13_ne : ¬ (pf ≠ 0 ∧ (13 : ℕ) = pf) := fun ⟨h0, he⟩ => (hpf_ne_small h0).2.2.2.2.2.1 he.symm
      have hβ13 : β 13 = 14 / 12 := by simp [β, h13_ne]; norm_num
      have h1 := prod_subset_one_le hlo_sub
        (fun q hq => (hβS q (Finset.mem_filter.mp hq).1).1)
        (fun q hq => by simp at hq; subst hq; rw [hβ13]; norm_num)
      rw [Finset.prod_singleton, hβ13] at h1; exact h1
    have hZ := zleaf_peel_bound hz (by norm_num) S β (14 / 12) hβS hSform hlo (by norm_num)
    have hX : ∏ x ∈ L, β x ≤ ((b3 * b31 * b127) * (2048 / 2047)) *
        ((14 / 12) * (((16 * 7 : ℚ) / (16 * 7 - 2)) * ((7 ^ 2 : ℚ) / (7 ^ 2 - 3)))) := by
      rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 7 ∣ x + 1) β, mul_comm]
      exact mul_le_mul hM hZ (Finset.prod_nonneg fun q hq => (hβS q hq).1) (by norm_num [b3, b31, b61, b127])
    exact close_17 hm (hmain1.trans (mul_le_mul_of_nonneg_left hX (by positivity)))
      (by norm_num) (by norm_num [b3, b31, b61, b127]) (by norm_num [b3, b31, b61, b127])
  · have hM : ∏ x ∈ L.filter (fun x => ¬ z ∣ x + 1), β x ≤ (b3 * b7 * b31 * b127) * (2048 / 2047) := by
      have h := mersenne_bound β (L.filter (fun x => ¬ z ∣ x + 1))
        (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1)
        (fun x hx => by
          obtain ⟨hxL, hnz⟩ := Finset.mem_filter.mp hx
          exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnz (hleafz x hxL c hc h2 hd ▸ hd)))
        (fun x hx => ⟨hpos x (Finset.mem_filter.mp hx).1, (hBd x (hLP (Finset.mem_filter.mp hx).1)).2⟩)
        (by rw [show β 3 = b3 by simp [β], show β 7 = b7 by simp [β, hz7eq],
              show β 31 = b31 by simp [β], show β 127 = b127 by simp [β]]
            norm_num [b3, b7, b13, b103, b31, b61, b127])
      rw [show β 3 = b3 by simp [β], show β 7 = b7 by simp [β, hz7eq],
        show β 31 = b31 by simp [β], show β 127 = b127 by simp [β]] at h
      linarith
    by_cases hz29 : 29 ≤ z
    · have hZ0 := zleaf_box_bound hz hz7 (k0 := 1) (j0 := 1) (by norm_num) (by norm_num) S β hβS hSform
      have hZ : ∏ q ∈ S, β q ≤ 29 / 26 := by
        have h1 : ((2 : ℚ) ^ (1 - 1) * (z : ℚ) ^ 1) / ((2 : ℚ) ^ (1 - 1) * (z : ℚ) ^ 1 - 3) =
            (z : ℚ) / ((z : ℚ) - 3) := by simp
        rw [h1] at hZ0
        have hz29q : (29 : ℚ) ≤ z := by exact_mod_cast hz29
        exact hZ0.trans (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
      have hK29 : 1 + 1 / (z : ℚ) ^ 2 ≤ 1 + 1 / (29 : ℚ) ^ 2 := by
        have hz29q : (29 : ℚ) ≤ z := by exact_mod_cast hz29
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 29 ^ 2) (show (29 : ℚ) ^ 2 ≤ z ^ 2 by nlinarith)
        linarith
      have hX : ∏ x ∈ L, β x ≤ ((b3 * b7 * b31 * b127) * (2048 / 2047)) * (29 / 26) := by
        rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => z ∣ x + 1) β, mul_comm]
        exact mul_le_mul hM hZ (Finset.prod_nonneg fun q hq => (hβS q hq).1)
          (by norm_num [b3, b7, b13, b103, b31, b61, b127])
      have hprod_nn : 0 ≤ ∏ x ∈ L, β x := Finset.prod_nonneg fun x hx => (hpos x hx).le
      have ha := mul_le_mul_of_nonneg_left hK29 (by positivity : (0 : ℚ) ≤ 1 + 1 / (2 : ℚ) ^ m)
      have hmain2 := (hmain1.trans (mul_le_mul_of_nonneg_right ha hprod_nn)).trans
        (mul_le_mul_of_nonneg_left hX (by positivity))
      exact close_17 hm hmain2 (by norm_num)
        (by norm_num [b3, b7, b13, b103, b31, b61, b127])
        (by norm_num [b3, b7, b13, b103, b31, b61, b127])
    · have hz_small : z = 11 ∨ z = 13 ∨ z = 17 ∨ z = 19 ∨ z = 23 := by
        have hzlt : z < 29 := by omega
        interval_cases z <;> first | (norm_num at hz; done) | omega
      have close_small : ∀ (A : Finset ℕ) (M_small : ℚ),
          (∀ q ∈ S.filter (fun q => padicValNat z (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 4), q ∈ A) →
          (∀ q ∈ A, 1 ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1)) →
          ∏ q ∈ A, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ M_small → 0 ≤ M_small →
          (1 + 1 / (2 : ℚ) ^ 17) * (1 + 1 / (z : ℚ) ^ 2) *
            (((b3 * b7 * b31 * b127) * (2048 / 2047)) *
              (M_small * (((16 * (z : ℚ)) / (16 * (z : ℚ) - 2)) * (((z : ℚ) ^ 2) / ((z : ℚ) ^ 2 - 3))))) < 2 →
          False := by
        intro A M_small hsub hA1 hprodA hMnn hnum
        have hlo : ∏ q ∈ S.filter (fun q => padicValNat z (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 4), β q ≤ M_small := by
          have h1 : ∏ q ∈ S.filter (fun q => padicValNat z (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 4), β q ≤
              ∏ q ∈ S.filter (fun q => padicValNat z (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 4),
                (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
            Finset.prod_le_prod (fun q hq => (hβS q (Finset.mem_filter.mp hq).1).1)
              (fun q hq => (hβS q (Finset.mem_filter.mp hq).1).2)
          have hsub' : S.filter (fun q => padicValNat z (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 4) ⊆ A :=
            fun q hq => hsub q hq
          have h2 := prod_subset_one_le (f := fun (q : ℕ) => ((q : ℚ) + 1) / ((q : ℚ) - 1)) hsub'
            (fun q hq => zero_le_one.trans (hA1 q (hsub q hq))) hA1
          exact h1.trans (h2.trans hprodA)
        have hZ := zleaf_peel_bound hz hz7 S β M_small hβS hSform hlo hMnn
        have hX : ∏ x ∈ L, β x ≤ ((b3 * b7 * b31 * b127) * (2048 / 2047)) *
            (M_small * (((16 * (z : ℚ)) / (16 * (z : ℚ) - 2)) * (((z : ℚ) ^ 2) / ((z : ℚ) ^ 2 - 3)))) := by
          rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => z ∣ x + 1) β, mul_comm]
          exact mul_le_mul hM hZ (Finset.prod_nonneg fun q hq => (hβS q hq).1)
            (by norm_num [b3, b7, b13, b103, b31, b61, b127])
        have hz7q : (7 : ℚ) ≤ z := by exact_mod_cast hz7
        have hRnn : 0 ≤ ((b3 * b7 * b31 * b127) * (2048 / 2047)) *
            (M_small * (((16 * (z : ℚ)) / (16 * (z : ℚ) - 2)) * (((z : ℚ) ^ 2) / ((z : ℚ) ^ 2 - 3)))) :=
          mul_nonneg (by norm_num [b3, b7, b13, b103, b31, b61, b127])
            (mul_nonneg hMnn (mul_nonneg (div_nonneg (by linarith) (by linarith))
              (div_nonneg (by positivity) (by nlinarith))))
        exact close_17 hm (hmain1.trans (mul_le_mul_of_nonneg_left hX (by positivity)))
          (by positivity) hRnn hnum
      have hsmall_k : ∀ q ∈ S.filter (fun q => padicValNat z (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 4),
          ∃ k, 1 ≤ k ∧ k ≤ 4 ∧ q = 2 ^ k * z - 1 := by
        intro q hq; obtain ⟨hqS, hvz, hv2⟩ := Finset.mem_filter.mp hq
        obtain ⟨k, j, hk1, hj1, hkj⟩ := hSform q hqS
        haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        haveI : Fact z.Prime := ⟨hz⟩
        have hk_eq : k = padicValNat 2 (q + 1) := by
          rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
            padicValNat.eq_zero_of_not_dvd (fun hd => by
              have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp (Nat.prime_two.dvd_of_dvd_pow hd); omega),
            add_zero]
        have hj_eq : j = padicValNat z (q + 1) := by
          rw [hkj, padicValNat.mul (by positivity) (by positivity),
            padicValNat.eq_zero_of_not_dvd (fun hd => by
              have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hd); omega),
            zero_add, padicValNat.prime_pow]
        have hj1' : j = 1 := by omega
        rw [hj1', pow_one] at hkj; exact ⟨k, hk1, by omega, by omega⟩
      rcases hz_small with rfl | rfl | rfl | rfl | rfl
      · refine close_small {43} (44 / 42) ?_ ?_ ?_ (by norm_num) (by norm_num [b3, b7, b13, b103, b31, b61, b127])
        · intro q hq; have hqS := (Finset.mem_filter.mp hq).1
          have hqp := (hP q (hLP (Finset.mem_filter.mp hqS).1)).1
          obtain ⟨h3q, h5q⟩ := hq_no35 q hqS; obtain ⟨k, hk1, hk4, hqeq⟩ := hsmall_k q hq
          simp only [Finset.mem_singleton]; rw [hqeq] at hqp h3q h5q ⊢
          interval_cases k <;> first | rfl | (norm_num at hqp; done) | (exact absurd (by decide) h3q) | (exact absurd (by decide) h5q)
        · intro q hq; simp at hq; subst hq; norm_num
        · simp; norm_num
      · refine close_small {103} (104 / 102) ?_ ?_ ?_ (by norm_num) (by norm_num [b3, b7, b13, b103, b31, b61, b127])
        · intro q hq; have hqS := (Finset.mem_filter.mp hq).1
          have hqp := (hP q (hLP (Finset.mem_filter.mp hqS).1)).1
          obtain ⟨h3q, h5q⟩ := hq_no35 q hqS; obtain ⟨k, hk1, hk4, hqeq⟩ := hsmall_k q hq
          simp only [Finset.mem_singleton]; rw [hqeq] at hqp h3q h5q ⊢
          interval_cases k <;> first | rfl | (norm_num at hqp; done) | (exact absurd (by decide) h3q) | (exact absurd (by decide) h5q)
        · intro q hq; simp at hq; subst hq; norm_num
        · simp; norm_num
      · refine close_small {67, 271} ((68 / 66) * (272 / 270)) ?_ ?_ ?_ (by norm_num) (by norm_num [b3, b7, b13, b103, b31, b61, b127])
        · intro q hq; have hqS := (Finset.mem_filter.mp hq).1
          have hqp := (hP q (hLP (Finset.mem_filter.mp hqS).1)).1
          obtain ⟨h3q, h5q⟩ := hq_no35 q hqS; obtain ⟨k, hk1, hk4, hqeq⟩ := hsmall_k q hq
          simp only [Finset.mem_insert, Finset.mem_singleton]; rw [hqeq] at hqp h3q h5q ⊢
          interval_cases k <;> first | (left; rfl) | (right; rfl) | (norm_num at hqp; done) | (exact absurd (by decide) h3q) | (exact absurd (by decide) h5q)
        · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> norm_num
        · rw [Finset.prod_pair (by norm_num)]; norm_num
      · refine close_small {37, 151} ((38 / 36) * (152 / 150)) ?_ ?_ ?_ (by norm_num) (by norm_num [b3, b7, b13, b103, b31, b61, b127])
        · intro q hq; have hqS := (Finset.mem_filter.mp hq).1
          have hqp := (hP q (hLP (Finset.mem_filter.mp hqS).1)).1
          obtain ⟨h3q, h5q⟩ := hq_no35 q hqS; obtain ⟨k, hk1, hk4, hqeq⟩ := hsmall_k q hq
          simp only [Finset.mem_insert, Finset.mem_singleton]; rw [hqeq] at hqp h3q h5q ⊢
          interval_cases k <;> first | (left; rfl) | (right; rfl) | (norm_num at hqp; done) | (exact absurd (by decide) h3q) | (exact absurd (by decide) h5q)
        · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> norm_num
        · rw [Finset.prod_pair (by norm_num)]; norm_num
      · refine close_small {367} (368 / 366) ?_ ?_ ?_ (by norm_num) (by norm_num [b3, b7, b13, b103, b31, b61, b127])
        · intro q hq; have hqS := (Finset.mem_filter.mp hq).1
          have hqp := (hP q (hLP (Finset.mem_filter.mp hqS).1)).1
          obtain ⟨h3q, h5q⟩ := hq_no35 q hqS; obtain ⟨k, hk1, hk4, hqeq⟩ := hsmall_k q hq
          simp only [Finset.mem_singleton]; rw [hqeq] at hqp h3q h5q ⊢
          interval_cases k <;> first | rfl | (norm_num at hqp; done) | (exact absurd (by decide) h3q) | (exact absurd (by decide) h5q)
        · intro q hq; simp at hq; subst hq; norm_num
        · simp; norm_num

-- Section 4. Elimination of z = 257 (Even e, not 5 | n).


theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R4.H1 := by
  refine ⟨16, ?_⟩
  intro n hn z hz hz7 _hzlt hs _hmod3 _hseven _h6 _h10 _h14 _h65 _h20 _h28 _h8 _h16 _h4096 _hex _ha10 ha_odd _hz89 _hq
  set a := padicValNat 2 n
  by_cases ha16 : a ≤ 16
  · exact ha16
  exfalso
  have hm17 : 17 ≤ a := by omega
  have hzn : z ∣ n := (dvd_pow_self z (by decide : 2 ≠ 0)).trans ((hs z).mpr rfl).2.2
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1 := by
    intro r hr hr2 hrz
    have rp := Nat.prime_of_mem_primeFactors hr
    have hpos := rp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    have hx : ¬ 2 ≤ n.factorization r := fun k =>
      hrz ((hs r).mp ⟨rp, hr2, (rp.pow_dvd_iff_le_factorization hn.2.ne').mpr k⟩)
    omega
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf (by omega) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  have hzP : z ∉ P := by simp [P]
  have he2 : 2 ≤ n.factorization z :=
    (hz.pow_dvd_iff_le_factorization hn.2.ne').mp ((hs z).mpr rfl).2.2
  obtain ⟨F1, -, -, F4, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow hz) E
  have h3a : 3 ∣ 2 ^ a + 1 :=
    (by norm_num : 3 ∣ 2 ^ 1 + 1).trans (tpd (d := 1) (by rcases ha_odd with ⟨k, hk⟩; omega))
  have h3cl : ∀ q ∈ P, ¬ 3 ∣ q + 1 := F4 3 Nat.prime_three (by norm_num) (by simp; omega) h3a
  have h5P : 5 ∉ P := fun h5 => h3cl 5 h5 (by decide)
  have h5cl : ∀ q ∈ P, ¬ 5 ∣ q + 1 := fun q hq hd =>
    h5P (F1 5 Nat.prime_five (by norm_num) (by simp; omega) q hq hd)
  exact kill_small_b3 hz hz7 he2 hm17 hP hzP E h5cl (Or.inl h3cl)

end OMA.P_Erdos1052_H2_R1_H4_R4_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R4.H1 :=
  OMA.P_Erdos1052_H2_R1_H4_R4_H1.step_proof
