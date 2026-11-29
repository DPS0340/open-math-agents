import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1

namespace OMA.IsolatedTerminalBound

open Finset

def oddPart (n : ℕ) : ℕ := n / 2 ^ (n.factorization 2)

theorem oddPart_spec {n : ℕ} (hn : 0 < n) :
    2 ^ (n.factorization 2) * oddPart n = n ∧ ¬ 2 ∣ oddPart n ∧ 0 < oddPart n := by
  have hd : 2 ^ (n.factorization 2) ∣ n := Nat.ordProj_dvd n 2
  have hmul : 2 ^ (n.factorization 2) * oddPart n = n := Nat.mul_div_cancel' hd
  have hpos : 0 < oddPart n := by
    by_contra h0
    have hze : oddPart n = 0 := by omega
    rw [hze, mul_zero] at hmul
    omega
  have hodd : ¬ 2 ∣ oddPart n := by
    intro h2
    have hpow : 2 ^ (n.factorization 2 + 1) ∣ n := calc
      2 ^ (n.factorization 2 + 1) = 2 ^ (n.factorization 2) * 2 := pow_succ _ _
      _ ∣ 2 ^ (n.factorization 2) * oddPart n := mul_dvd_mul_left _ h2
      _ = n := hmul
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp hpow
    omega
  exact ⟨hmul, hodd, hpos⟩

private theorem not_prime_of_eq_mul {n a b : ℕ} (ha : a ≠ 1) (hb : b ≠ 1) (h : n = a * b) :
    ¬ n.Prime := by
  rw [h]
  exact Nat.not_prime_mul ha hb

private theorem pow2_tail17_lb (N : ℕ) :
    (32767 : ℚ) / 32768 + 1 / (32768 * (2 : ℚ) ^ N) ≤
      ∏ m ∈ Finset.range N, (1 - 1 / ((2 : ℚ) ^ (m + 16))) := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ]
    have h2p : (1 : ℚ) ≤ (2 : ℚ) ^ n := one_le_pow₀ (by norm_num)
    have hpos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
    have hfac : (0 : ℚ) ≤ 1 - 1 / ((2 : ℚ) ^ (n + 16)) := by
      have : (1 : ℚ) ≤ (2 : ℚ) ^ (n + 16) := one_le_pow₀ (by norm_num)
      rw [sub_nonneg, div_le_one (by positivity)]
      exact this
    have hstep := mul_le_mul_of_nonneg_right ih hfac
    refine le_trans ?_ hstep
    set u : ℚ := 1 / (65536 * (2 : ℚ) ^ n)
    have hu_pos : 0 < u := by positivity
    have hu_le : u ≤ 1 / 65536 := by
      dsimp [u]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h1 : 1 / (32768 * (2 : ℚ) ^ (n + 1)) = u := by
      dsimp [u]; rw [pow_succ]; ring
    have h2 : 1 / (32768 * (2 : ℚ) ^ n) = 2 * u := by
      dsimp [u]; ring
    have h3 : 1 / ((2 : ℚ) ^ (n + 16)) = u := by
      dsimp [u]; rw [pow_add]; norm_num; ring
    rw [h1, h2, h3]
    nlinarith

private theorem pow2_tail17_prod_le (N : ℕ) :
    ∏ m ∈ Finset.range N, (((2 : ℚ) ^ (m + 17)) / ((2 : ℚ) ^ (m + 17) - 2)) ≤ 32768 / 32767 := by
  have hlb := pow2_tail17_lb N
  have hlb' : (32767 : ℚ) / 32768 < ∏ m ∈ Finset.range N, (1 - 1 / ((2 : ℚ) ^ (m + 16))) := by
    have : (0 : ℚ) < 1 / (32768 * (2 : ℚ) ^ N) := by positivity
    linarith
  have hprod :
      (∏ m ∈ Finset.range N, (((2 : ℚ) ^ (m + 17)) / ((2 : ℚ) ^ (m + 17) - 2))) *
      (∏ m ∈ Finset.range N, (1 - 1 / ((2 : ℚ) ^ (m + 16)))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one (fun m _ => ?_)
    have h2m : (1 : ℚ) ≤ (2 : ℚ) ^ m := one_le_pow₀ (by norm_num)
    have hden2 : (2 : ℚ) ^ (m + 16) ≠ 0 := by positivity
    have hbig : (65536 : ℚ) ≤ (2 : ℚ) ^ (m + 16) := by rw [pow_add]; norm_num; linarith
    have hden1 : (2 : ℚ) ^ (m + 16) - 1 ≠ 0 := by linarith
    rw [show (2 : ℚ) ^ (m + 17) = 2 * (2 : ℚ) ^ (m + 16) by rw [pow_succ]; ring]
    have hsimp : (2 * (2 : ℚ) ^ (m + 16)) / (2 * (2 : ℚ) ^ (m + 16) - 2) =
        (2 : ℚ) ^ (m + 16) / ((2 : ℚ) ^ (m + 16) - 1) := by
      rw [div_eq_div_iff (by linarith) hden1]; ring
    rw [hsimp]
    field_simp [hden1, hden2]
  have hmul :
      (∏ m ∈ Finset.range N, (((2 : ℚ) ^ (m + 17)) / ((2 : ℚ) ^ (m + 17) - 2))) * (32767 / 32768) ≤ 1 := by
    calc _ ≤ (∏ m ∈ Finset.range N, (((2 : ℚ) ^ (m + 17)) / ((2 : ℚ) ^ (m + 17) - 2))) *
              (∏ m ∈ Finset.range N, (1 - 1 / ((2 : ℚ) ^ (m + 16)))) := by
            apply mul_le_mul_of_nonneg_left hlb'.le
            apply Finset.prod_nonneg; intro m _
            have h2m : (1 : ℚ) ≤ (2 : ℚ) ^ m := one_le_pow₀ (by norm_num)
            have : (131072 : ℚ) ≤ (2 : ℚ) ^ (m + 17) := by rw [pow_add]; norm_num; linarith
            apply div_nonneg (by positivity) (by linarith)
      _ = 1 := hprod
  linarith

theorem E1_bound {E1 : Finset ℕ}
    (hE1 : ∀ r ∈ E1, r.Prime ∧ 383 < r ∧ oddPart (r + 1) = 1) :
    ∏ r ∈ E1, (((r : ℚ) + 1) / (r - 1)) ≤ (4096 / 4095 : ℚ) * (32768 / 32767) := by
  classical
  have hpow : ∀ r ∈ E1, r + 1 = 2 ^ ((r + 1).factorization 2) ∧
      ((r + 1).factorization 2 = 13 ∨ 17 ≤ (r + 1).factorization 2) := by
    intro r hr
    obtain ⟨hrp, hgt, hodd1⟩ := hE1 r hr
    have hsp := oddPart_spec (by omega : 0 < r + 1)
    have heq : r + 1 = 2 ^ ((r + 1).factorization 2) := by
      have := hsp.1; rw [hodd1, mul_one] at this; exact this.symm
    refine ⟨heq, ?_⟩
    by_contra hnot
    push Not at hnot
    have hle16 : (r + 1).factorization 2 ≤ 16 := by omega
    have hne13 : (r + 1).factorization 2 ≠ 13 := hnot.1
    interval_cases k : (r + 1).factorization 2
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact absurd hrp (not_prime_of_eq_mul (a := 7) (b := 73) (by decide) (by decide) (by omega))
    · exact absurd hrp (not_prime_of_eq_mul (a := 3) (b := 341) (by decide) (by decide) (by omega))
    · exact absurd hrp (not_prime_of_eq_mul (a := 23) (b := 89) (by decide) (by decide) (by omega))
    · exact absurd hrp (not_prime_of_eq_mul (a := 3) (b := 1365) (by decide) (by decide) (by omega))
    · exact hne13 rfl
    · exact absurd hrp (not_prime_of_eq_mul (a := 3) (b := 5461) (by decide) (by decide) (by omega))
    · exact absurd hrp (not_prime_of_eq_mul (a := 7) (b := 4681) (by decide) (by decide) (by omega))
    · exact absurd hrp (not_prime_of_eq_mul (a := 3) (b := 21845) (by decide) (by decide) (by omega))
  let E1_big := E1.erase 8191
  have hbig_ge17 : ∀ r ∈ E1_big, 17 ≤ (r + 1).factorization 2 ∧ r + 1 = 2 ^ ((r + 1).factorization 2) := by
    intro r hr
    have hrE := Finset.mem_of_mem_erase hr
    have hne := (Finset.mem_erase.mp hr).1
    obtain ⟨heq, hcases⟩ := hpow r hrE
    rcases hcases with h13 | h17
    · exfalso; rw [h13] at heq; omega
    · exact ⟨h17, heq⟩
  have hbig_le : ∏ r ∈ E1_big, (((r : ℚ) + 1) / (r - 1)) ≤ 32768 / 32767 := by
    let f : ℕ → ℕ := fun r => (r + 1).factorization 2 - 17
    have hinj : Set.InjOn f (E1_big : Set ℕ) := by
      intro a ha b hb hab
      obtain ⟨ha17, haeq⟩ := hbig_ge17 a ha
      obtain ⟨hb17, hbeq⟩ := hbig_ge17 b hb
      have hfeq : (a + 1).factorization 2 = (b + 1).factorization 2 := by dsimp [f] at hab; omega
      rw [hfeq] at haeq
      omega
    have hrew : ∏ r ∈ E1_big, (((r : ℚ) + 1) / (r - 1)) =
        ∏ m ∈ E1_big.image f, (((2 : ℚ) ^ (m + 17)) / ((2 : ℚ) ^ (m + 17) - 2)) := by
      rw [Finset.prod_image hinj]
      refine Finset.prod_congr rfl (fun r hr => ?_)
      obtain ⟨hr17, hreq⟩ := hbig_ge17 r hr
      have hfm : f r + 17 = (r + 1).factorization 2 := by dsimp [f]; omega
      rw [hfm]
      have hcast1 : (r : ℚ) + 1 = (2 : ℚ) ^ ((r + 1).factorization 2) := by exact_mod_cast hreq
      have hcast2 : (r : ℚ) - 1 = (2 : ℚ) ^ ((r + 1).factorization 2) - 2 := by linarith
      rw [hcast1, hcast2]
    rw [hrew]
    let N := (E1_big.image f).sup id + 1
    have hsub : E1_big.image f ⊆ Finset.range N := fun m hm =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))
    have hstep :
        ∏ m ∈ E1_big.image f, (((2 : ℚ) ^ (m + 17)) / ((2 : ℚ) ^ (m + 17) - 2)) ≤
        ∏ m ∈ Finset.range N, (((2 : ℚ) ^ (m + 17)) / ((2 : ℚ) ^ (m + 17) - 2)) := by
      refine Finset.prod_le_prod_of_subset_of_one_le hsub ?_ ?_
      · intro m _
        have h2m : (1 : ℚ) ≤ (2 : ℚ) ^ m := one_le_pow₀ (by norm_num)
        have : (131072 : ℚ) ≤ (2 : ℚ) ^ (m + 17) := by rw [pow_add]; norm_num; linarith
        apply div_nonneg (by positivity) (by linarith)
      · intro m _ _
        have h2m : (1 : ℚ) ≤ (2 : ℚ) ^ m := one_le_pow₀ (by norm_num)
        have : (131072 : ℚ) ≤ (2 : ℚ) ^ (m + 17) := by rw [pow_add]; norm_num; linarith
        rw [one_le_div (by linarith)]; linarith
    exact hstep.trans (pow2_tail17_prod_le N)
  by_cases h8191 : (8191 : ℕ) ∈ E1
  · rw [← Finset.mul_prod_erase E1 (fun r => (((r : ℚ) + 1) / (r - 1))) h8191]
    have hval : (((8191 : ℕ) : ℚ) + 1) / ((8191 : ℕ) - 1) = 4096 / 4095 := by norm_num
    rw [hval]
    exact mul_le_mul_of_nonneg_left hbig_le (by norm_num)
  · have heq : E1_big = E1 := Finset.erase_eq_of_notMem h8191
    rw [← heq]
    calc ∏ r ∈ E1_big, (((r : ℚ) + 1) / (r - 1))
        ≤ 32768 / 32767 := hbig_le
      _ ≤ (4096 / 4095 : ℚ) * (32768 / 32767) := by norm_num

def W (w3 wP w47 : ℚ) (P n : ℕ) : ℚ :=
  w3 ^ (n.factorization 3) * wP ^ (n.factorization P) * w47 ^ (n.factorization 47)

theorem fac_eq {n p k : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hd1 : p ^ k ∣ n) (hd2 : ¬ p ^ (k + 1) ∣ n) : n.factorization p = k := by
  have h1 := (hp.pow_dvd_iff_le_factorization hn).mp hd1
  have h2 : ¬ k + 1 ≤ n.factorization p := fun h => hd2 ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  omega

private theorem W_one (w3 wP w47 : ℚ) (P : ℕ) : W w3 wP w47 P 1 = 1 := by
  simp [W]

private theorem W_mul (w3 wP w47 : ℚ) (P : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    W w3 wP w47 P (a * b) = W w3 wP w47 P a * W w3 wP w47 P b := by
  simp only [W, Nat.factorization_mul ha hb, Finsupp.add_apply, pow_add]
  ring

theorem W_prod (w3 wP w47 : ℚ) (P : ℕ) (S : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ x ∈ S, f x ≠ 0) :
    ∏ x ∈ S, W w3 wP w47 P (f x) = W w3 wP w47 P (∏ x ∈ S, f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [W_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self _ _)
    have hfs : ∀ x ∈ s, f x ≠ 0 := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hprod_ne : ∏ x ∈ s, f x ≠ 0 := Finset.prod_ne_zero_iff.mpr hfs
    rw [ih hfs, W_mul w3 wP w47 P hfa hprod_ne]

theorem W_mono_dvd {w3 wP w47 : ℚ} (h3 : 1 ≤ w3) (hP : 1 ≤ wP) (h47 : 1 ≤ w47)
    (P : ℕ) {a b : ℕ} (hab : a ∣ b) (hb : b ≠ 0) :
    W w3 wP w47 P a ≤ W w3 wP w47 P b := by
  have ha : a ≠ 0 := fun h0 => hb (zero_dvd_iff.mp (h0 ▸ hab))
  have hle := (Nat.factorization_le_iff_dvd ha hb).mpr hab
  dsimp [W]
  have h1 : w3 ^ (a.factorization 3) ≤ w3 ^ (b.factorization 3) :=
    pow_le_pow_right₀ h3 (hle 3)
  have h2 : wP ^ (a.factorization P) ≤ wP ^ (b.factorization P) :=
    pow_le_pow_right₀ hP (hle P)
  have h3' : w47 ^ (a.factorization 47) ≤ w47 ^ (b.factorization 47) :=
    pow_le_pow_right₀ h47 (hle 47)
  have p2 : (0 : ℚ) ≤ wP ^ (a.factorization P) := pow_nonneg (by linarith) _
  have p3 : (0 : ℚ) ≤ w47 ^ (a.factorization 47) := pow_nonneg (by linarith) _
  have q1 : (0 : ℚ) ≤ w3 ^ (b.factorization 3) := pow_nonneg (by linarith) _
  have q2 : (0 : ℚ) ≤ wP ^ (b.factorization P) := pow_nonneg (by linarith) _
  exact mul_le_mul (mul_le_mul h1 h2 p2 q1) h3' p3 (mul_nonneg q1 q2)

private theorem dvd_three_pow_mul_two_primes {d P k : ℕ} (hP : P.Prime) (h3P : 3 ≠ P) (hP47 : P ≠ 47)
    (hd : d ∣ 3 ^ k * P * 47) :
    d.factorization 3 ≤ k ∧ d.factorization P ≤ 1 ∧ d.factorization 47 ≤ 1 ∧
      d = 3 ^ (d.factorization 3) * P ^ (d.factorization P) * 47 ^ (d.factorization 47) := by
  have hMne : 3 ^ k * P * 47 ≠ 0 := by
    have := hP.ne_zero; positivity
  have hd0 : d ≠ 0 := fun h => hMne (zero_dvd_iff.mp (h ▸ hd))
  have hle := (Nat.factorization_le_iff_dvd hd0 hMne).mpr hd
  have hsupp : d.factorization.support ⊆ ({3, P, 47} : Finset ℕ) := by
    intro q hq
    rw [Nat.support_factorization] at hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd : q ∣ 3 ^ k * P * 47 := (Nat.dvd_of_mem_primeFactors hq).trans hd
    rcases hqp.dvd_mul.mp hqd with h1 | h47
    · rcases hqp.dvd_mul.mp h1 with h3 | hP'
      · have h3e := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_three).mp (hqp.dvd_of_dvd_pow h3)
        simp [h3e]
      · have hPe := (Nat.prime_dvd_prime_iff_eq hqp hP).mp hP'
        simp [hPe]
    · have h47e := (Nat.prime_dvd_prime_iff_eq hqp (by decide : Nat.Prime 47)).mp h47
      simp [h47e]
  have hfac_M : ∀ q : ℕ, (3 ^ k * P * 47).factorization q =
      (if q = 3 then k else 0) + (if q = P then 1 else 0) + (if q = 47 then 1 else 0) := by
    intro q
    rw [Nat.factorization_mul (mul_ne_zero (by positivity) hP.ne_zero) (by decide),
      Nat.factorization_mul (by positivity) hP.ne_zero]
    simp only [Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_three,
      Nat.Prime.factorization hP, Nat.Prime.factorization (by decide : Nat.Prime 47),
      Finsupp.single_apply]
    split_ifs <;> omega
  have h3le : d.factorization 3 ≤ k := by
    have := hle 3; rw [hfac_M 3] at this
    have h347 : (3 : ℕ) ≠ 47 := by decide
    simp only [↓reduceIte, h3P, h347] at this; omega
  have hPle : d.factorization P ≤ 1 := by
    have := hle P; rw [hfac_M P] at this
    simp only [↓reduceIte, Ne.symm h3P, hP47] at this; omega
  have h47le : d.factorization 47 ≤ 1 := by
    have := hle 47; rw [hfac_M 47] at this
    have h473 : (47 : ℕ) ≠ 3 := by decide
    simp only [↓reduceIte, h473, Ne.symm hP47] at this; omega
  have hprod : (d.factorization.prod fun p e => p ^ e) = d := Nat.prod_factorization_pow_eq_self hd0
  have heq : d = 3 ^ (d.factorization 3) * P ^ (d.factorization P) * 47 ^ (d.factorization 47) := by
    have h347 : (3 : ℕ) ≠ 47 := by decide
    calc d = (d.factorization.prod fun p e => p ^ e) := hprod.symm
      _ = ∏ p ∈ ({3, P, 47} : Finset ℕ), p ^ d.factorization p :=
        Finsupp.prod_of_support_subset d.factorization hsupp (fun p e => p ^ e) (fun _ _ => pow_zero _)
      _ = 3 ^ (d.factorization 3) * P ^ (d.factorization P) * 47 ^ (d.factorization 47) := by
        rw [Finset.prod_insert (by simp [h3P, h347]), Finset.prod_insert (by simp [hP47]), Finset.prod_singleton]
        ring
  exact ⟨h3le, hPle, h47le, heq⟩

private theorem ratio_le_of_ge {r M : ℕ} {w : ℚ} (hM : 2 < M) (hr : M ≤ r + 1)
    (hw : (M : ℚ) / (M - 2) ≤ w) : (((r : ℚ) + 1) / (r - 1)) ≤ w := by
  have hMq : (2 : ℚ) < M := by exact_mod_cast hM
  have hrq : (M : ℚ) ≤ (r : ℚ) + 1 := by exact_mod_cast hr
  have hstep : (((r : ℚ) + 1) / (r - 1)) ≤ (M : ℚ) / (M - 2) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  exact hstep.trans hw

theorem elem_bound_18 {r : ℕ} (hrp : r.Prime) (hgt : 2207 < r)
    (hdvd : oddPart (r + 1) ∣ 87561) (hne1 : oddPart (r + 1) ≠ 1) :
    (((r : ℚ) + 1) / (r - 1)) ≤ W (3001 / 3000) (8001 / 8000) (8001 / 8000) 23 (oddPart (r + 1)) := by
  have hsp := oddPart_spec (by omega : 0 < r + 1)
  set a := (r + 1).factorization 2
  have heq0 : 2 ^ a * oddPart (r + 1) = r + 1 := hsp.1
  have ha1 : 1 ≤ a := by
    by_contra ha0
    have h0 : a = 0 := by omega
    rw [h0, pow_zero, one_mul] at heq0
    have hrodd : r % 2 = 1 := by have := hrp.eq_two_or_odd; omega
    exact hsp.2.1 (by omega)
  have hdvd' : oddPart (r + 1) ∣ 3 ^ 4 * 23 * 47 := by simpa using hdvd
  obtain ⟨he3, he23, he47, hd_form⟩ :=
    dvd_three_pow_mul_two_primes (by decide : Nat.Prime 23) (by decide) (by decide) hdvd'
  dsimp only [W]
  set e3 := (oddPart (r + 1)).factorization 3
  set e23 := (oddPart (r + 1)).factorization 23
  set e47 := (oddPart (r + 1)).factorization 47
  have heq : 2 ^ a * (3 ^ e3 * 23 ^ e23 * 47 ^ e47) = r + 1 := hd_form ▸ heq0
  have hge_of_a : ∀ (k : ℕ), k ≤ a → 2 ^ k * (3 ^ e3 * 23 ^ e23 * 47 ^ e47) ≤ r + 1 := fun k hk => by
    rw [← heq]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk)
  interval_cases e3 <;> interval_cases e23 <;> interval_cases e47
  · -- (0,0,0): d = 1
    simp at hd_form; exact absurd hd_form hne1
  · -- (0,0,1): d = 47, minA = 9, composites 3007, 6015, 12031
    have h9 : 9 ≤ a := by
      by_contra hlt
      have : a ≤ 8 := by omega
      interval_cases a
      · omega
      · omega
      · omega
      · omega
      · omega
      · exact absurd hrp (not_prime_of_eq_mul (a := 31) (b := 97) (by decide) (by decide) (by omega))
      · exact absurd hrp (not_prime_of_eq_mul (a := 3) (b := 2005) (by decide) (by decide) (by omega))
      · exact absurd hrp (not_prime_of_eq_mul (a := 53) (b := 227) (by decide) (by decide) (by omega))
    exact ratio_le_of_ge (M := 24064) (by decide) (by simpa using hge_of_a 9 h9) (by norm_num)
  · -- (0,1,0): d = 23, minA = 10, composites 2943, 5887, 11775
    have h10 : 10 ≤ a := by
      by_contra hlt
      have : a ≤ 9 := by omega
      interval_cases a
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · exact absurd hrp (not_prime_of_eq_mul (a := 3) (b := 981) (by decide) (by decide) (by omega))
      · exact absurd hrp (not_prime_of_eq_mul (a := 7) (b := 841) (by decide) (by decide) (by omega))
      · exact absurd hrp (not_prime_of_eq_mul (a := 3) (b := 3925) (by decide) (by decide) (by omega))
    exact ratio_le_of_ge (M := 23552) (by decide) (by simpa using hge_of_a 10 h10) (by norm_num)
  · -- (0,1,1): d = 1081, minA = 3, composite 4323
    have h3 : 3 ≤ a := by
      by_contra hlt
      have : a ≤ 2 := by omega
      interval_cases a
      · omega
      · exact absurd hrp (not_prime_of_eq_mul (a := 3) (b := 1441) (by decide) (by decide) (by omega))
    exact ratio_le_of_ge (M := 8648) (by decide) (by simpa using hge_of_a 3 h3) (by norm_num)
  · -- (1,0,0): d = 3, minA = 11, composite 3071
    have h11 : 11 ≤ a := by
      by_contra hlt
      have : a ≤ 10 := by omega
      interval_cases a <;> first | omega | exact absurd hrp (not_prime_of_eq_mul (a := 37) (b := 83) (by decide) (by decide) (by omega))
    exact ratio_le_of_ge (M := 6144) (by decide) (by simpa using hge_of_a 11 h11) (by norm_num)
  · -- (1,0,1): d = 141, minA = 5, composite 2255
    have h5 : 5 ≤ a := by
      by_contra hlt
      have : a ≤ 4 := by omega
      interval_cases a <;> first | omega | exact absurd hrp (not_prime_of_eq_mul (a := 5) (b := 451) (by decide) (by decide) (by omega))
    exact ratio_le_of_ge (M := 4512) (by decide) (by simpa using hge_of_a 5 h5) (by norm_num)
  · -- (1,1,0): d = 69, minA = 6
    have h6 : 6 ≤ a := by by_contra hlt; have : a ≤ 5 := (by omega); interval_cases a <;> omega
    exact ratio_le_of_ge (M := 4416) (by decide) (by simpa using hge_of_a 6 h6) (by norm_num)
  · -- (1,1,1): d = 3243, minA = 1
    exact ratio_le_of_ge (M := 6486) (by decide) (by simpa using hge_of_a 1 ha1) (by norm_num)
  · -- (2,0,0): d = 9, minA = 9, composite 2303
    have h9 : 9 ≤ a := by
      by_contra hlt
      have : a ≤ 8 := by omega
      interval_cases a <;> first | omega | exact absurd hrp (not_prime_of_eq_mul (a := 7) (b := 329) (by decide) (by decide) (by omega))
    exact ratio_le_of_ge (M := 4608) (by decide) (by simpa using hge_of_a 9 h9) (by norm_num)
  · -- (2,0,1): d = 423, minA = 3
    have h3 : 3 ≤ a := by by_contra hlt; have : a ≤ 2 := (by omega); interval_cases a <;> omega
    exact ratio_le_of_ge (M := 3384) (by decide) (by simpa using hge_of_a 3 h3) (by norm_num)
  · -- (2,1,0): d = 207, minA = 4
    have h4 : 4 ≤ a := by by_contra hlt; have : a ≤ 3 := (by omega); interval_cases a <;> omega
    exact ratio_le_of_ge (M := 3312) (by decide) (by simpa using hge_of_a 4 h4) (by norm_num)
  · -- (2,1,1): d = 9729, minA = 1
    exact ratio_le_of_ge (M := 19458) (by decide) (by simpa using hge_of_a 1 ha1) (by norm_num)
  · -- (3,0,0): d = 27, minA = 7
    have h7 : 7 ≤ a := by by_contra hlt; have : a ≤ 6 := (by omega); interval_cases a <;> omega
    exact ratio_le_of_ge (M := 3456) (by decide) (by simpa using hge_of_a 7 h7) (by norm_num)
  · -- (3,0,1): d = 1269, minA = 1
    exact ratio_le_of_ge (M := 2538) (by decide) (by simpa using hge_of_a 1 ha1) (by norm_num)
  · -- (3,1,0): d = 621, minA = 2
    have h2 : 2 ≤ a := by by_contra hlt; have : a ≤ 1 := (by omega); interval_cases a <;> omega
    exact ratio_le_of_ge (M := 2484) (by decide) (by simpa using hge_of_a 2 h2) (by norm_num)
  · -- (3,1,1): d = 29187, minA = 1
    exact ratio_le_of_ge (M := 58374) (by decide) (by simpa using hge_of_a 1 ha1) (by norm_num)
  · -- (4,0,0): d = 81, minA = 5
    have h5 : 5 ≤ a := by by_contra hlt; have : a ≤ 4 := (by omega); interval_cases a <;> omega
    exact ratio_le_of_ge (M := 2592) (by decide) (by simpa using hge_of_a 5 h5) (by norm_num)
  · -- (4,0,1): d = 3807, minA = 1
    exact ratio_le_of_ge (M := 7614) (by decide) (by simpa using hge_of_a 1 ha1) (by norm_num)
  · -- (4,1,0): d = 1863, minA = 1
    exact ratio_le_of_ge (M := 3726) (by decide) (by simpa using hge_of_a 1 ha1) (by norm_num)
  · -- (4,1,1): d = 87561, minA = 1
    exact ratio_le_of_ge (M := 175122) (by decide) (by simpa using hge_of_a 1 ha1) (by norm_num)

theorem elem_bound_20 {r : ℕ} (hrp : r.Prime) (hgt : 383 < r)
    (hdvd : oddPart (r + 1) ∣ 354051) (hne1 : oddPart (r + 1) ≠ 1) :
    (((r : ℚ) + 1) / (r - 1)) ≤ W (645 / 644) (992 / 990) (752 / 750) 31 (oddPart (r + 1)) := by
  have hsp := oddPart_spec (by omega : 0 < r + 1)
  set a := (r + 1).factorization 2
  have heq0 : 2 ^ a * oddPart (r + 1) = r + 1 := hsp.1
  have ha1 : 1 ≤ a := by
    by_contra ha0
    have h0 : a = 0 := by omega
    rw [h0, pow_zero, one_mul] at heq0
    have hrodd : r % 2 = 1 := by have := hrp.eq_two_or_odd; omega
    exact hsp.2.1 (by omega)
  have hdvd' : oddPart (r + 1) ∣ 3 ^ 5 * 31 * 47 := by simpa using hdvd
  obtain ⟨he3, he31, he47, hd_form⟩ :=
    dvd_three_pow_mul_two_primes (by decide : Nat.Prime 31) (by decide) (by decide) hdvd'
  dsimp only [W]
  set e3 := (oddPart (r + 1)).factorization 3
  set e31 := (oddPart (r + 1)).factorization 31
  set e47 := (oddPart (r + 1)).factorization 47
  have heq : 2 ^ a * (3 ^ e3 * 31 ^ e31 * 47 ^ e47) = r + 1 := hd_form ▸ heq0
  have hge_of_a : ∀ (k : ℕ), k ≤ a → 2 ^ k * (3 ^ e3 * 31 ^ e31 * 47 ^ e47) ≤ r + 1 := fun k hk => by
    rw [← heq]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk)
  interval_cases e3 <;> interval_cases e31 <;> interval_cases e47
  · -- (0,0,0): d = 1
    simp at hd_form; exact absurd hd_form hne1
  · -- (0,0,1): d = 47, minA = 4
    have h4 : 4 ≤ a := by by_contra hlt; have : a ≤ 3 := (by omega); interval_cases a <;> omega
    exact ratio_le_of_ge (M := 752) (by decide) (by simpa using hge_of_a 4 h4) (by norm_num)
  · -- (0,1,0): d = 31, minA = 5, composite 495
    have h5 : 5 ≤ a := by
      by_contra hlt
      have : a ≤ 4 := by omega
      interval_cases a <;> first | omega | exact absurd hrp (not_prime_of_eq_mul (a := 3) (b := 165) (by decide) (by decide) (by omega))
    exact ratio_le_of_ge (M := 992) (by decide) (by simpa using hge_of_a 5 h5) (by norm_num)
  · -- (0,1,1): d = 1457, minA = 1
    exact ratio_le_of_ge (M := 2914) (by decide) (by simpa using hge_of_a 1 ha1) (by norm_num)
  · -- (1,0,0): d = 3, minA = 9, composite 767
    have h9 : 9 ≤ a := by
      by_contra hlt
      have : a ≤ 8 := by omega
      interval_cases a <;> first | omega | exact absurd hrp (not_prime_of_eq_mul (a := 13) (b := 59) (by decide) (by decide) (by omega))
    exact ratio_le_of_ge (M := 1536) (by decide) (by simpa using hge_of_a 9 h9) (by norm_num)
  · -- (1,0,1): d = 141, minA = 2
    have h2 : 2 ≤ a := by by_contra hlt; have : a ≤ 1 := (by omega); interval_cases a <;> omega
    exact ratio_le_of_ge (M := 564) (by decide) (by simpa using hge_of_a 2 h2) (by norm_num)
  · -- (1,1,0): d = 93, minA = 3
    have h3 : 3 ≤ a := by by_contra hlt; have : a ≤ 2 := (by omega); interval_cases a <;> omega
    exact ratio_le_of_ge (M := 744) (by decide) (by simpa using hge_of_a 3 h3) (by norm_num)
  · -- (1,1,1): d = 4371, minA = 1
    exact ratio_le_of_ge (M := 8742) (by decide) (by simpa using hge_of_a 1 ha1) (by norm_num)
  · -- (2,0,0): d = 9, minA = 7, composite 575
    have h7 : 7 ≤ a := by
      by_contra hlt
      have : a ≤ 6 := by omega
      interval_cases a <;> first | omega | exact absurd hrp (not_prime_of_eq_mul (a := 5) (b := 115) (by decide) (by decide) (by omega))
    exact ratio_le_of_ge (M := 1152) (by decide) (by simpa using hge_of_a 7 h7) (by norm_num)
  · -- (2,0,1): d = 423, minA = 1
    exact ratio_le_of_ge (M := 846) (by decide) (by simpa using hge_of_a 1 ha1) (by norm_num)
  · -- (2,1,0): d = 279, minA = 1
    exact ratio_le_of_ge (M := 558) (by decide) (by simpa using hge_of_a 1 ha1) (by norm_num)
  · -- (2,1,1): d = 13113, minA = 1
    exact ratio_le_of_ge (M := 26226) (by decide) (by simpa using hge_of_a 1 ha1) (by norm_num)
  · -- (3,0,0): d = 27, minA = 4
    have h4 : 4 ≤ a := by by_contra hlt; have : a ≤ 3 := (by omega); interval_cases a <;> omega
    exact ratio_le_of_ge (M := 432) (by decide) (by simpa using hge_of_a 4 h4) (by norm_num)
  · -- (3,0,1): d = 1269, minA = 1
    exact ratio_le_of_ge (M := 2538) (by decide) (by simpa using hge_of_a 1 ha1) (by norm_num)
  · -- (3,1,0): d = 837, minA = 1
    exact ratio_le_of_ge (M := 1674) (by decide) (by simpa using hge_of_a 1 ha1) (by norm_num)
  · -- (3,1,1): d = 39339, minA = 1
    exact ratio_le_of_ge (M := 78678) (by decide) (by simpa using hge_of_a 1 ha1) (by norm_num)
  · -- (4,0,0): d = 81, minA = 3
    have h3 : 3 ≤ a := by by_contra hlt; have : a ≤ 2 := (by omega); interval_cases a <;> omega
    exact ratio_le_of_ge (M := 648) (by decide) (by simpa using hge_of_a 3 h3) (by norm_num)
  · -- (4,0,1): d = 3807, minA = 1
    exact ratio_le_of_ge (M := 7614) (by decide) (by simpa using hge_of_a 1 ha1) (by norm_num)
  · -- (4,1,0): d = 2511, minA = 1
    exact ratio_le_of_ge (M := 5022) (by decide) (by simpa using hge_of_a 1 ha1) (by norm_num)
  · -- (4,1,1): d = 118017, minA = 1
    exact ratio_le_of_ge (M := 236034) (by decide) (by simpa using hge_of_a 1 ha1) (by norm_num)
  · -- (5,0,0): d = 243, minA = 1
    exact ratio_le_of_ge (M := 486) (by decide) (by simpa using hge_of_a 1 ha1) (by norm_num)
  · -- (5,0,1): d = 11421, minA = 1
    exact ratio_le_of_ge (M := 22842) (by decide) (by simpa using hge_of_a 1 ha1) (by norm_num)
  · -- (5,1,0): d = 7533, minA = 1
    exact ratio_le_of_ge (M := 15066) (by decide) (by simpa using hge_of_a 1 ha1) (by norm_num)
  · -- (5,1,1): d = 354051, minA = 1
    exact ratio_le_of_ge (M := 708102) (by decide) (by simpa using hge_of_a 1 ha1) (by norm_num)

theorem prod_oddPart_dvd {E2 : Finset ℕ} {j c : ℕ}
    (hE2 : ∀ r ∈ E2, 0 < r + 1)
    (hdvd : 3 * (∏ r ∈ E2, (r + 1)) ∣ 2 ^ j * c) :
    ∏ r ∈ E2, oddPart (r + 1) ∣ c / 3 := by
  have hd1 : ∏ r ∈ E2, oddPart (r + 1) ∣ ∏ r ∈ E2, (r + 1) :=
    Finset.prod_dvd_prod_of_dvd _ _ (fun r hr =>
      ⟨2 ^ ((r + 1).factorization 2), by rw [mul_comm]; exact (oddPart_spec (hE2 r hr)).1.symm⟩)
  have h3d : 3 * ∏ r ∈ E2, oddPart (r + 1) ∣ 2 ^ j * c :=
    (mul_dvd_mul_left 3 hd1).trans hdvd
  have hcop : Nat.Coprime (3 * ∏ r ∈ E2, oddPart (r + 1)) (2 ^ j) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.mul_left
    · decide
    · exact Nat.Coprime.prod_left (fun r hr =>
        (Nat.prime_two.coprime_iff_not_dvd.mpr (oddPart_spec (hE2 r hr)).2.1).symm)
  have h3c : 3 * ∏ r ∈ E2, oddPart (r + 1) ∣ c := hcop.dvd_of_dvd_mul_left h3d
  rcases h3c with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  calc c / 3 = (3 * ((∏ r ∈ E2, oddPart (r + 1)) * k)) / 3 := by rw [hk, mul_assoc]
    _ = (∏ r ∈ E2, oddPart (r + 1)) * k := Nat.mul_div_cancel_left _ (by decide)

end OMA.IsolatedTerminalBound

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro v c hvc E hE ⟨j, hj⟩
  let E1 := E.filter (fun r => OMA.IsolatedTerminalBound.oddPart (r + 1) = 1)
  let E2 := E.filter (fun r => OMA.IsolatedTerminalBound.oddPart (r + 1) ≠ 1)
  have hsplit : ∏ r ∈ E, (((r : ℚ) + 1) / (r - 1)) =
      (∏ r ∈ E1, (((r : ℚ) + 1) / (r - 1))) * (∏ r ∈ E2, (((r : ℚ) + 1) / (r - 1))) :=
    (Finset.prod_filter_mul_prod_filter_not E
      (fun r => OMA.IsolatedTerminalBound.oddPart (r + 1) = 1)
      (fun r => (((r : ℚ) + 1) / (r - 1)))).symm
  have hj2 : 3 * (∏ r ∈ E2, (r + 1)) ∣ 2 ^ j * c :=
    (mul_dvd_mul_left 3 (Finset.prod_dvd_prod_of_subset _ _ (fun r => r + 1)
      (Finset.filter_subset _ _))).trans hj
  have hodd_dvd : ∏ r ∈ E2, OMA.IsolatedTerminalBound.oddPart (r + 1) ∣ c / 3 :=
    OMA.IsolatedTerminalBound.prod_oddPart_dvd (fun r _ => by omega) hj2
  have hE2_nonneg : (0 : ℚ) ≤ ∏ r ∈ E2, (((r : ℚ) + 1) / (r - 1)) :=
    Finset.prod_nonneg (fun r hr => by
      have hgt := (hE r (Finset.mem_filter.mp hr).1).2
      have hrq : (383 : ℚ) < r := by
        split_ifs at hgt <;> exact_mod_cast (by omega : 383 < r)
      apply div_nonneg (by linarith) (by linarith))
  have hE1_le : ∏ r ∈ E1, (((r : ℚ) + 1) / (r - 1)) ≤ (4096 / 4095 : ℚ) * (32768 / 32767) :=
    OMA.IsolatedTerminalBound.E1_bound (fun r hr => by
      have hrE := (Finset.mem_filter.mp hr).1
      have hgt := (hE r hrE).2
      refine ⟨(hE r hrE).1, ?_, (Finset.mem_filter.mp hr).2⟩
      split_ifs at hgt <;> omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hvc
  rcases hvc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- (18, 262683)
    have hE2_le : ∏ r ∈ E2, (((r : ℚ) + 1) / (r - 1)) ≤
        OMA.IsolatedTerminalBound.W (3001 / 3000) (8001 / 8000) (8001 / 8000) 23 87561 := by
      calc ∏ r ∈ E2, (((r : ℚ) + 1) / (r - 1))
          ≤ ∏ r ∈ E2, OMA.IsolatedTerminalBound.W (3001 / 3000) (8001 / 8000) (8001 / 8000) 23
              (OMA.IsolatedTerminalBound.oddPart (r + 1)) := by
            refine Finset.prod_le_prod ?_ ?_
            · intro r hr
              have hgt := (hE r (Finset.mem_filter.mp hr).1).2
              simp only [↓reduceIte] at hgt
              have hrq : (2207 : ℚ) < r := by exact_mod_cast hgt
              apply div_nonneg (by linarith) (by linarith)
            · intro r hr
              have hrE := (Finset.mem_filter.mp hr).1
              have hne1 := (Finset.mem_filter.mp hr).2
              have hgt := (hE r hrE).2
              simp only [↓reduceIte] at hgt
              have hr_dvd : OMA.IsolatedTerminalBound.oddPart (r + 1) ∣ 87561 :=
                (Finset.dvd_prod_of_mem (fun x => OMA.IsolatedTerminalBound.oddPart (x + 1)) hr).trans hodd_dvd
              exact OMA.IsolatedTerminalBound.elem_bound_18 (hE r hrE).1 hgt hr_dvd hne1
        _ = OMA.IsolatedTerminalBound.W (3001 / 3000) (8001 / 8000) (8001 / 8000) 23
              (∏ r ∈ E2, OMA.IsolatedTerminalBound.oddPart (r + 1)) :=
            OMA.IsolatedTerminalBound.W_prod _ _ _ _ _ _ (fun r _ =>
              (OMA.IsolatedTerminalBound.oddPart_spec (by omega : 0 < r + 1)).2.2.ne')
        _ ≤ OMA.IsolatedTerminalBound.W (3001 / 3000) (8001 / 8000) (8001 / 8000) 23 87561 :=
            OMA.IsolatedTerminalBound.W_mono_dvd (by norm_num) (by norm_num) (by norm_num) 23 hodd_dvd (by decide)
    rw [hsplit]
    calc (∏ r ∈ E1, (((r : ℚ) + 1) / (r - 1))) * (∏ r ∈ E2, (((r : ℚ) + 1) / (r - 1)))
        ≤ ((4096 / 4095 : ℚ) * (32768 / 32767)) *
            OMA.IsolatedTerminalBound.W (3001 / 3000) (8001 / 8000) (8001 / 8000) 23 87561 :=
          mul_le_mul hE1_le hE2_le hE2_nonneg (by norm_num)
      _ ≤ ((2 : ℚ) ^ 40 / (2 ^ 40 + 1)) * ((262683 : ℚ) / 2 ^ 18) := by
          simp [OMA.IsolatedTerminalBound.W,
            show (87561 : ℕ).factorization 3 = 4 from OMA.IsolatedTerminalBound.fac_eq (by decide) (by decide) (by decide) (by decide),
            show (87561 : ℕ).factorization 23 = 1 from OMA.IsolatedTerminalBound.fac_eq (by decide) (by decide) (by decide) (by decide),
            show (87561 : ℕ).factorization 47 = 1 from OMA.IsolatedTerminalBound.fac_eq (by decide) (by decide) (by decide) (by decide)]
          norm_num
  · -- (20, 1062153)
    have hE2_le : ∏ r ∈ E2, (((r : ℚ) + 1) / (r - 1)) ≤
        OMA.IsolatedTerminalBound.W (645 / 644) (992 / 990) (752 / 750) 31 354051 := by
      calc ∏ r ∈ E2, (((r : ℚ) + 1) / (r - 1))
          ≤ ∏ r ∈ E2, OMA.IsolatedTerminalBound.W (645 / 644) (992 / 990) (752 / 750) 31
              (OMA.IsolatedTerminalBound.oddPart (r + 1)) := by
            refine Finset.prod_le_prod ?_ ?_
            · intro r hr
              have hgt := (hE r (Finset.mem_filter.mp hr).1).2
              simp only [show ¬(20 : ℕ) = 18 by decide, ↓reduceIte] at hgt
              have hrq : (383 : ℚ) < r := by exact_mod_cast hgt
              apply div_nonneg (by linarith) (by linarith)
            · intro r hr
              have hrE := (Finset.mem_filter.mp hr).1
              have hne1 := (Finset.mem_filter.mp hr).2
              have hgt := (hE r hrE).2
              simp only [show ¬(20 : ℕ) = 18 by decide, ↓reduceIte] at hgt
              have hr_dvd : OMA.IsolatedTerminalBound.oddPart (r + 1) ∣ 354051 :=
                (Finset.dvd_prod_of_mem (fun x => OMA.IsolatedTerminalBound.oddPart (x + 1)) hr).trans hodd_dvd
              exact OMA.IsolatedTerminalBound.elem_bound_20 (hE r hrE).1 hgt hr_dvd hne1
        _ = OMA.IsolatedTerminalBound.W (645 / 644) (992 / 990) (752 / 750) 31
              (∏ r ∈ E2, OMA.IsolatedTerminalBound.oddPart (r + 1)) :=
            OMA.IsolatedTerminalBound.W_prod _ _ _ _ _ _ (fun r _ =>
              (OMA.IsolatedTerminalBound.oddPart_spec (by omega : 0 < r + 1)).2.2.ne')
        _ ≤ OMA.IsolatedTerminalBound.W (645 / 644) (992 / 990) (752 / 750) 31 354051 :=
            OMA.IsolatedTerminalBound.W_mono_dvd (by norm_num) (by norm_num) (by norm_num) 31 hodd_dvd (by decide)
    rw [hsplit]
    calc (∏ r ∈ E1, (((r : ℚ) + 1) / (r - 1))) * (∏ r ∈ E2, (((r : ℚ) + 1) / (r - 1)))
        ≤ ((4096 / 4095 : ℚ) * (32768 / 32767)) *
            OMA.IsolatedTerminalBound.W (645 / 644) (992 / 990) (752 / 750) 31 354051 :=
          mul_le_mul hE1_le hE2_le hE2_nonneg (by norm_num)
      _ ≤ ((2 : ℚ) ^ 40 / (2 ^ 40 + 1)) * ((1062153 : ℚ) / 2 ^ 20) := by
          simp [OMA.IsolatedTerminalBound.W,
            show (354051 : ℕ).factorization 3 = 5 from OMA.IsolatedTerminalBound.fac_eq (by decide) (by decide) (by decide) (by decide),
            show (354051 : ℕ).factorization 31 = 1 from OMA.IsolatedTerminalBound.fac_eq (by decide) (by decide) (by decide) (by decide),
            show (354051 : ℕ).factorization 47 = 1 from OMA.IsolatedTerminalBound.fac_eq (by decide) (by decide) (by decide) (by decide)]
          norm_num
