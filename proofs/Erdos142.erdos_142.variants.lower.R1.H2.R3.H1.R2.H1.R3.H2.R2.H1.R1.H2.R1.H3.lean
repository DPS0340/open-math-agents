import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R3.H2.R2.H1.R1.H2.R1.H3

Credit: @DPS0340
-/

namespace W70P_Erdos142_variantslowerR1H2R3H1R2H1R3H2R2H1R1H2R1H3

open scoped BigOperators

private noncomputable def eChar (q : ℕ) (z : ZMod q) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((z.val : ℕ) : ℂ) / (q : ℂ))

private lemma eChar_zero (q : ℕ) [NeZero q] : eChar q 0 = 1 := by
  simp [eChar]

private lemma eChar_add (q : ℕ) [NeZero q] (a b : ZMod q) :
    eChar q (a + b) = eChar q a * eChar q b := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  let k : ℕ := (a.val + b.val) / q
  have hnat : (a + b).val + q * k = a.val + b.val := by
    rw [ZMod.val_add]
    exact Nat.mod_add_div (a.val + b.val) q
  have hC : (((a + b).val : ℕ) : ℂ) + (q : ℂ) * (k : ℂ) = ((a.val : ℕ) : ℂ) + ((b.val : ℕ) : ℂ) := by
    exact_mod_cast hnat
  have harg : 2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (q : ℂ) +
      2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (q : ℂ) =
      2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (q : ℂ) +
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    calc 2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (q : ℂ) +
          2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (q : ℂ)
        = (2 * Real.pi * Complex.I) * (((a.val : ℕ) : ℂ) + ((b.val : ℕ) : ℂ)) / (q : ℂ) := by ring
      _ = (2 * Real.pi * Complex.I) * ((((a + b).val : ℕ) : ℂ) + (q : ℂ) * (k : ℂ)) / (q : ℂ) := by rw [← hC]
      _ = 2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (q : ℂ) +
          (k : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hq]
  dsimp only [eChar]
  rw [← Complex.exp_add, harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

private lemma norm_eChar (q : ℕ) (a : ZMod q) : ‖eChar q a‖ = 1 := by
  dsimp only [eChar]
  have harg : 2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (q : ℂ) =
      (((2 * Real.pi * ((a.val : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma conj_eChar (q : ℕ) [NeZero q] (a : ZMod q) :
    starRingEnd ℂ (eChar q a) = eChar q (-a) := by
  have h1 : eChar q a * eChar q (-a) = 1 := by rw [← eChar_add, add_neg_cancel, eChar_zero]
  have h2 : eChar q a * starRingEnd ℂ (eChar q a) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_eChar]; norm_num
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) (h2.trans h1.symm)

private lemma sum_eChar_mul (q : ℕ) [NeZero q] (c : ZMod q) :
    ∑ x : ZMod q, eChar q (x * c) = if c = 0 then (q : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc; simp [eChar_zero, ZMod.card q]
  · rw [if_neg hc]
    have hne1 : eChar q c ≠ 1 := by
      intro h1
      rw [eChar, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : ((c.val : ℕ) : ℂ) / (q : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc (2 * Real.pi * Complex.I) * (((c.val : ℕ) : ℂ) / (q : ℂ))
            = 2 * Real.pi * Complex.I * ((c.val : ℕ) : ℂ) / (q : ℂ) := by ring
          _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
          _ = (2 * Real.pi * Complex.I) * (n : ℂ) := mul_comm _ _
      have hdiv' : ((((c.val : ℕ) : ℝ) / (q : ℝ) : ℝ) : ℂ) = ((n : ℝ) : ℂ) := by
        push_cast; exact hdiv
      have hre : ((c.val : ℕ) : ℝ) / (q : ℝ) = (n : ℝ) := Complex.ofReal_injective hdiv'
      have hc_pos : 0 < c.val := Nat.pos_of_ne_zero fun h0 => hc ((ZMod.val_eq_zero c).mp h0)
      have hc_lt : c.val < q := c.val_lt
      have h0n : (0 : ℝ) < (n : ℝ) := by rw [← hre]; positivity
      have hn1 : (n : ℝ) < 1 := by rw [← hre, div_lt_one hqpos]; exact_mod_cast hc_lt
      have h0nZ : (0 : ℤ) < n := by exact_mod_cast h0n
      have hn1Z : n < (1 : ℤ) := by exact_mod_cast hn1
      omega
    have hshift : eChar q c * ∑ x : ZMod q, eChar q (x * c) = ∑ x : ZMod q, eChar q (x * c) := by
      rw [Finset.mul_sum]
      calc ∑ x : ZMod q, eChar q c * eChar q (x * c)
          = ∑ x : ZMod q, eChar q ((x + 1) * c) := Finset.sum_congr rfl fun x _ => by
              rw [← eChar_add]; congr 1; ring
        _ = ∑ x : ZMod q, eChar q (x * c) :=
              Fintype.sum_equiv (Equiv.addRight (1 : ZMod q)) _ _ fun _ => rfl
    have hsub : (eChar q c - 1) * ∑ x : ZMod q, eChar q (x * c) = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne1)

private noncomputable def fSum (q : ℕ) [NeZero q] (g : ZMod q → ℝ) (r : ZMod q) : ℂ :=
  ∑ x : ZMod q, ((g x : ℝ) : ℂ) * eChar q (x * r)

private lemma norm_sq_fSum_cast (q : ℕ) [NeZero q] (g : ZMod q → ℝ) (r : ZMod q) :
    ((‖fSum q g r‖ : ℂ) ^ 2) =
      ∑ x : ZMod q, ∑ y : ZMod q, ((g x * g y : ℝ) : ℂ) * eChar q ((x - y) * r) := by
  have h1 : ((‖fSum q g r‖ : ℂ) ^ 2) = fSum q g r * starRingEnd ℂ (fSum q g r) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [h1, fSum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul, Complex.conj_ofReal, conj_eChar]
  have he : eChar q (x * r) * eChar q (-(y * r)) = eChar q ((x - y) * r) := by
    rw [← eChar_add]; congr 1; ring
  push_cast; linear_combination ((g x : ℂ) * (g y : ℂ)) * he

private lemma norm_fSum_le (q : ℕ) [NeZero q] (g : ZMod q → ℝ) (hg : ∀ x, |g x| ≤ 1) (r : ZMod q) :
    ‖fSum q g r‖ ≤ (q : ℝ) := by
  dsimp only [fSum]
  calc ‖∑ x : ZMod q, ((g x : ℝ) : ℂ) * eChar q (x * r)‖
      ≤ ∑ x : ZMod q, ‖((g x : ℝ) : ℂ) * eChar q (x * r)‖ := norm_sum_le _ _
    _ ≤ ∑ _x : ZMod q, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_eChar, mul_one]; exact hg x
    _ = (q : ℝ) := by simp [ZMod.card q]

private lemma parseval_l2 (q : ℕ) [NeZero q] (g : ZMod q → ℝ) :
    ∑ r : ZMod q, ‖fSum q g r‖ ^ 2 = (q : ℝ) * ∑ x : ZMod q, (g x) ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [norm_sq_fSum_cast]
  rw [Finset.sum_comm]
  calc ∑ x : ZMod q, ∑ r : ZMod q, ∑ y : ZMod q, ((g x * g y : ℝ) : ℂ) * eChar q ((x - y) * r)
      = ∑ x : ZMod q, ∑ y : ZMod q, ((g x * g y : ℝ) : ℂ) * ∑ r : ZMod q, eChar q (r * (x - y)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by rw [mul_comm (x - y) r]
    _ = ∑ x : ZMod q, ∑ y : ZMod q, if y = x then (q : ℂ) * ((g x : ℂ) ^ 2) else 0 := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [sum_eChar_mul]
        by_cases hxy : y = x
        · subst hxy; simp [sq]; ring
        · have hsub : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
          simp [hxy, hsub]
    _ = (q : ℂ) * ∑ x : ZMod q, (g x : ℂ) ^ 2 := by
        simp [Finset.mul_sum]

private lemma u2_parseval (q : ℕ) [NeZero q] (g : ZMod q → ℝ) :
    (q : ℝ) * (∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ x : ZMod q,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂)) =
      ∑ r : ZMod q, ‖fSum q g r‖ ^ 4 := by
  apply Complex.ofReal_injective
  push_cast
  symm
  have h4 : ∀ r : ZMod q, ((‖fSum q g r‖ : ℂ) ^ 4) =
      ((‖fSum q g r‖ : ℂ) ^ 2) * ((‖fSum q g r‖ : ℂ) ^ 2) := fun r => by ring
  simp_rw [h4, norm_sq_fSum_cast]
  have hstep1 : ∑ r : ZMod q,
      (∑ x : ZMod q, ∑ y : ZMod q, ((g x * g y : ℝ) : ℂ) * eChar q ((x - y) * r)) *
      (∑ z : ZMod q, ∑ w : ZMod q, ((g z * g w : ℝ) : ℂ) * eChar q ((z - w) * r)) =
      ∑ x : ZMod q, ∑ y : ZMod q, ∑ z : ZMod q, ∑ w : ZMod q,
        ((g x * g y * g z * g w : ℝ) : ℂ) * ∑ r : ZMod q, eChar q (r * (x - y + z - w)) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ => ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    have he : eChar q ((x - y) * r) * eChar q ((z - w) * r) = eChar q (r * (x - y + z - w)) := by
      rw [← eChar_add]; congr 1; ring
    push_cast; linear_combination ((g x : ℂ) * (g y : ℂ) * (g z : ℂ) * (g w : ℂ)) * he
  rw [hstep1]
  have hstep2 : ∑ x : ZMod q, ∑ y : ZMod q, ∑ z : ZMod q, ∑ w : ZMod q,
      ((g x * g y * g z * g w : ℝ) : ℂ) * ∑ r : ZMod q, eChar q (r * (x - y + z - w)) =
      (q : ℂ) * ∑ x : ZMod q, ∑ y : ZMod q, ∑ z : ZMod q,
        ((g x * g y * g z * g (x - y + z) : ℝ) : ℂ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
    have hinner : ∑ w : ZMod q, ((g x * g y * g z * g w : ℝ) : ℂ) *
        ∑ r : ZMod q, eChar q (r * (x - y + z - w)) =
        ∑ w : ZMod q, if w = x - y + z then (q : ℂ) * ((g x * g y * g z * g (x - y + z) : ℝ) : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [sum_eChar_mul]
      by_cases hw : w = x - y + z
      · subst hw; simp [sub_self]; ring
      · have hne : x - y + z - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
        simp [hw, hne]
    rw [hinner]; simp
  rw [hstep2]
  congr 1
  have hre : ∑ x : ZMod q, ∑ y : ZMod q, ∑ z : ZMod q, ((g x * g y * g z * g (x - y + z) : ℝ) : ℂ) =
      ∑ x : ZMod q, ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ((g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Fintype.sum_equiv (Equiv.addLeft x) (fun h₁ => ∑ z : ZMod q, ((g x * g (x + h₁) * g z * g (x - (x + h₁) + z) : ℝ) : ℂ))
        (fun y => ∑ z : ZMod q, ((g x * g y * g z * g (x - y + z) : ℝ) : ℂ)) (fun _ => rfl)]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [← Fintype.sum_equiv (Equiv.addLeft (x + h₁))
        (fun h₂ => ((g x * g (x + h₁) * g (x + h₁ + h₂) * g (x - (x + h₁) + (x + h₁ + h₂)) : ℝ) : ℂ))
        (fun z => ((g x * g (x + h₁) * g z * g (x - (x + h₁) + z) : ℝ) : ℂ)) (fun _ => rfl)]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    have harg : x - (x + h₁) + (x + h₁ + h₂) = x + h₂ := by ring
    rw [harg]; push_cast; ring
  rw [hre]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h₂ _ => Finset.sum_congr rfl fun x _ => by push_cast; ring

private lemma u2_max_spectrum (q : ℕ) [NeZero q] (g : ZMod q → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ r₀ : ZMod q,
      ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ x : ZMod q,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) ≤ (q : ℝ) * ‖fSum q g r₀‖ ^ 2 := by
  have hne : (Finset.univ : Finset (ZMod q)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨r₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun r : ZMod q => ‖fSum q g r‖ ^ 2) hne
  refine ⟨r₀, ?_⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hl4 := u2_parseval q g
  have hl2 := parseval_l2 q g
  have hsum_g2 : ∑ x : ZMod q, (g x) ^ 2 ≤ (q : ℝ) := by
    calc ∑ x : ZMod q, (g x) ^ 2 ≤ ∑ _x : ZMod q, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
          have hx := hg x; rw [abs_le] at hx; nlinarith
      _ = (q : ℝ) := by simp [ZMod.card q]
  have h4le : ∑ r : ZMod q, ‖fSum q g r‖ ^ 4 ≤ ‖fSum q g r₀‖ ^ 2 * ∑ r : ZMod q, ‖fSum q g r‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have hle := hmax r (Finset.mem_univ r)
    have hnn : 0 ≤ ‖fSum q g r‖ ^ 2 := sq_nonneg _
    nlinarith [show ‖fSum q g r‖ ^ 4 = (‖fSum q g r‖ ^ 2) * (‖fSum q g r‖ ^ 2) by ring]
  have hmul : (q : ℝ) * (∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ x : ZMod q,
      g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂)) ≤ (q : ℝ) * ((q : ℝ) * ‖fSum q g r₀‖ ^ 2) := by
    rw [hl4]
    have h1 : ‖fSum q g r₀‖ ^ 2 * ((q : ℝ) * ∑ x : ZMod q, (g x) ^ 2) ≤ ‖fSum q g r₀‖ ^ 2 * ((q : ℝ) * (q : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_g2 hqpos.le) (sq_nonneg _)
    rw [hl2] at h4le
    linarith
  exact le_of_mul_le_mul_left hmul hqpos

private lemma cs_pair_finset {α : Type*} (s : Finset α) (a b : α → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) := by
  have h0 : (0 : ℝ) ≤ ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 =
      2 * (∑ i ∈ s, a i ^ 2) * (∑ j ∈ s, b j ^ 2) - 2 * (∑ i ∈ s, a i * b i) ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_pow]
    have h1 : ∑ i ∈ s, ∑ j ∈ s, a i ^ 2 * b j ^ 2 = (∑ i ∈ s, a i ^ 2) * (∑ j ∈ s, b j ^ 2) := by
      calc ∑ i ∈ s, ∑ j ∈ s, a i ^ 2 * b j ^ 2
          = ∑ i ∈ s, a i ^ 2 * ∑ j ∈ s, b j ^ 2 := Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = (∑ i ∈ s, a i ^ 2) * (∑ j ∈ s, b j ^ 2) := (Finset.sum_mul _ _ _).symm
    have h3 : ∑ i ∈ s, ∑ j ∈ s, a j ^ 2 * b i ^ 2 = (∑ i ∈ s, a i ^ 2) * (∑ j ∈ s, b j ^ 2) := by
      rw [Finset.sum_comm]
      exact h1
    have h2 : ∑ i ∈ s, ∑ j ∈ s, 2 * (a i * b j) * (a j * b i) = 2 * (∑ i ∈ s, a i * b i) ^ 2 := by
      calc ∑ i ∈ s, ∑ j ∈ s, 2 * (a i * b j) * (a j * b i)
          = ∑ i ∈ s, ∑ j ∈ s, (2 * (a i * b i)) * (a j * b j) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i ∈ s, (2 * (a i * b i)) * ∑ j ∈ s, a j * b j :=
            Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = (∑ i ∈ s, 2 * (a i * b i)) * ∑ j ∈ s, a j * b j := (Finset.sum_mul _ _ _).symm
        _ = (2 * ∑ i ∈ s, a i * b i) * ∑ j ∈ s, a j * b j := by rw [← Finset.mul_sum]
        _ = 2 * (∑ i ∈ s, a i * b i) ^ 2 := by ring
    rw [h1, h2, h3]; ring
  linarith

private lemma cs_ones_finset {α : Type*} (s : Finset α) (a : α → ℝ) :
    (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, a i ^ 2 := by
  have h := cs_pair_finset s (fun _ => (1 : ℝ)) a
  simpa using h

private lemma gowers_u3_energy_core (q : ℕ) [NeZero q] (f : ZMod q → ℝ) (ξ : ZMod q → ZMod q)
    (hf : ∀ x, |f x| ≤ 1) :
    (∑ h : ZMod q, ‖fSum q (fun x => f x * f (x + h)) (ξ h)‖ ^ 2) ^ 4 ≤
      (q : ℝ) ^ 9 *
        ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
          (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
            ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) := by
  classical
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  let S : ℝ := ∑ h : ZMod q, ‖fSum q (fun x => f x * f (x + h)) (ξ h)‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let innerC : ZMod q → ZMod q → ℂ := fun d z =>
    ∑ x : ZMod q, ((f x * f (x + d) : ℝ) : ℂ) * eChar q (-(d * ξ (z - x)))
  have hS_cast : (S : ℂ) =
      ∑ d : ZMod q, ∑ z : ZMod q, ((f z * f (z + d) : ℝ) : ℂ) * innerC d z := by
    dsimp only [S, innerC]
    push_cast
    simp_rw [norm_sq_fSum_cast]
    have h1 : ∀ h : ZMod q, ∑ x : ZMod q, ∑ y : ZMod q,
        ((f x * f (x + h) * (f y * f (y + h)) : ℝ) : ℂ) * eChar q ((x - y) * ξ h) =
        ∑ d : ZMod q, ∑ x : ZMod q,
          ((f x * f (x + h) * (f (x + d) * f (x + d + h)) : ℝ) : ℂ) * eChar q (-(d * ξ h)) := by
      intro h
      have hre : ∀ x : ZMod q, ∑ y : ZMod q,
          ((f x * f (x + h) * (f y * f (y + h)) : ℝ) : ℂ) * eChar q ((x - y) * ξ h) =
          ∑ d : ZMod q,
            ((f x * f (x + h) * (f (x + d) * f (x + d + h)) : ℝ) : ℂ) * eChar q (-(d * ξ h)) := by
        intro x
        rw [← Fintype.sum_equiv (Equiv.addLeft x)
          (fun d => ((f x * f (x + h) * (f (x + d) * f (x + d + h)) : ℝ) : ℂ) * eChar q ((x - (x + d)) * ξ h))
          (fun y => ((f x * f (x + h) * (f y * f (y + h)) : ℝ) : ℂ) * eChar q ((x - y) * ξ h))
          (fun _ => rfl)]
        refine Finset.sum_congr rfl fun d _ => by congr 2; ring
      simp_rw [hre]; rw [Finset.sum_comm]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    have h2 : ∀ x : ZMod q, ∑ h : ZMod q,
        ((f x * f (x + h) * (f (x + d) * f (x + d + h)) : ℝ) : ℂ) * eChar q (-(d * ξ h)) =
        ∑ z : ZMod q,
          ((f z * f (z + d) : ℝ) : ℂ) * (((f x * f (x + d) : ℝ) : ℂ) * eChar q (-(d * ξ (z - x)))) := by
      intro x
      rw [← Fintype.sum_equiv (Equiv.subRight x)
        (fun z => ((f x * f (x + (z - x)) * (f (x + d) * f (x + d + (z - x))) : ℝ) : ℂ) * eChar q (-(d * ξ (z - x))))
        (fun h => ((f x * f (x + h) * (f (x + d) * f (x + d + h)) : ℝ) : ℂ) * eChar q (-(d * ξ h)))
        (fun _ => rfl)]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hz1 : x + (z - x) = z := by ring
      have hz2 : x + d + (z - x) = z + d := by ring
      rw [hz1, hz2]; push_cast; ring
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => by
      push_cast; rw [Finset.mul_sum]
  let T : ℝ := ∑ d : ZMod q, ∑ z : ZMod q, ‖innerC d z‖ ^ 2
  have hS_le : S ≤ ∑ p : ZMod q × ZMod q, ‖innerC p.1 p.2‖ := by
    have hnorm : S = ‖(S : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS_nn]
    rw [hnorm, hS_cast, Fintype.sum_prod_type]
    calc ‖∑ d : ZMod q, ∑ z : ZMod q, ((f z * f (z + d) : ℝ) : ℂ) * innerC d z‖
        ≤ ∑ d : ZMod q, ‖∑ z : ZMod q, ((f z * f (z + d) : ℝ) : ℂ) * innerC d z‖ := norm_sum_le _ _
      _ ≤ ∑ d : ZMod q, ∑ z : ZMod q, ‖((f z * f (z + d) : ℝ) : ℂ) * innerC d z‖ :=
          Finset.sum_le_sum fun d _ => norm_sum_le _ _
      _ ≤ ∑ d : ZMod q, ∑ z : ZMod q, ‖innerC d z‖ :=
          Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun z _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hf2 : |f z * f (z + d)| ≤ 1 := by
              rw [abs_mul]; exact mul_le_one₀ (hf z) (abs_nonneg _) (hf (z + d))
            nlinarith [norm_nonneg (innerC d z)]
  have hCS1 : S ^ 2 ≤ (q : ℝ) ^ 2 * T := by
    have hsq := pow_le_pow_left₀ hS_nn hS_le 2
    have hcs := cs_ones_finset (Finset.univ : Finset (ZMod q × ZMod q)) (fun p => ‖innerC p.1 p.2‖)
    have hcard : ((Finset.univ : Finset (ZMod q × ZMod q)).card : ℝ) = (q : ℝ) ^ 2 := by
      simp [Finset.card_univ, Fintype.card_prod, ZMod.card q, sq]
    rw [hcard] at hcs
    simp_rw [Fintype.sum_prod_type] at hsq hcs
    exact hsq.trans hcs
  have hT_eq : T = ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
      ‖fSum q (fun w => f w * f (w + (h₁ - h₂))) (ξ h₁ - ξ h₂)‖ ^ 2 := by
    apply Complex.ofReal_injective
    dsimp only [T]
    push_cast
    have hinner_sq : ∀ d z : ZMod q, ((‖innerC d z‖ : ℂ) ^ 2) =
        ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
          ((f (z - h₁) * f (z - h₁ + d) * (f (z - h₂) * f (z - h₂ + d)) : ℝ) : ℂ) *
          eChar q (d * (ξ h₂ - ξ h₁)) := by
      intro d z
      have hmc : ((‖innerC d z‖ : ℂ) ^ 2) = innerC d z * starRingEnd ℂ (innerC d z) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hmc]
      dsimp only [innerC]
      rw [map_sum, Finset.sum_mul]
      rw [← Fintype.sum_equiv (Equiv.subLeft z)
        (fun h₁ => ((f (z - h₁) * f (z - h₁ + d) : ℝ) : ℂ) * eChar q (-(d * ξ (z - (z - h₁)))) *
          ∑ x' : ZMod q, starRingEnd ℂ (((f x' * f (x' + d) : ℝ) : ℂ) * eChar q (-(d * ξ (z - x')))))
        (fun x => ((f x * f (x + d) : ℝ) : ℂ) * eChar q (-(d * ξ (z - x))) *
          ∑ x' : ZMod q, starRingEnd ℂ (((f x' * f (x' + d) : ℝ) : ℂ) * eChar q (-(d * ξ (z - x')))))
        (fun _ => rfl)]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.mul_sum]
      rw [← Fintype.sum_equiv (Equiv.subLeft z)
        (fun h₂ => ((f (z - h₁) * f (z - h₁ + d) : ℝ) : ℂ) * eChar q (-(d * ξ (z - (z - h₁)))) *
          starRingEnd ℂ (((f (z - h₂) * f (z - h₂ + d) : ℝ) : ℂ) * eChar q (-(d * ξ (z - (z - h₂))))))
        (fun x' => ((f (z - h₁) * f (z - h₁ + d) : ℝ) : ℂ) * eChar q (-(d * ξ (z - (z - h₁)))) *
          starRingEnd ℂ (((f x' * f (x' + d) : ℝ) : ℂ) * eChar q (-(d * ξ (z - x')))))
        (fun _ => rfl)]
      refine Finset.sum_congr rfl fun h₂ _ => ?_
      rw [map_mul, Complex.conj_ofReal, conj_eChar, sub_sub_cancel, sub_sub_cancel]
      have he : eChar q (-(d * ξ h₁)) * eChar q (-( -(d * ξ h₂))) = eChar q (d * (ξ h₂ - ξ h₁)) := by
        rw [← eChar_add]; congr 1; ring
      push_cast
      linear_combination ((f (z - h₁) : ℂ) * (f (z - h₁ + d) : ℂ) * (f (z - h₂) : ℂ) * (f (z - h₂ + d) : ℂ)) * he
    simp_rw [hinner_sq]
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext z; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext d; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [norm_sq_fSum_cast, Finset.sum_comm]
    rw [← Fintype.sum_equiv (Equiv.addRight h₁)
      (fun w => ∑ d : ZMod q, ((f (w + h₁ - h₁) * f (w + h₁ - h₁ + d) * (f (w + h₁ - h₂) * f (w + h₁ - h₂ + d)) : ℝ) : ℂ) * eChar q (d * (ξ h₂ - ξ h₁)))
      (fun z => ∑ d : ZMod q, ((f (z - h₁) * f (z - h₁ + d) * (f (z - h₂) * f (z - h₂ + d)) : ℝ) : ℂ) * eChar q (d * (ξ h₂ - ξ h₁)))
      (fun _ => rfl)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Fintype.sum_equiv (Equiv.subRight w)
      (fun u => ((f (w + h₁ - h₁) * f (w + h₁ - h₁ + (u - w)) * (f (w + h₁ - h₂) * f (w + h₁ - h₂ + (u - w))) : ℝ) : ℂ) * eChar q ((u - w) * (ξ h₂ - ξ h₁)))
      (fun d => ((f (w + h₁ - h₁) * f (w + h₁ - h₁ + d) * (f (w + h₁ - h₂) * f (w + h₁ - h₂ + d)) : ℝ) : ℂ) * eChar q (d * (ξ h₂ - ξ h₁)))
      (fun _ => rfl)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have ha1 : w + h₁ - h₁ = w := by ring
    have ha2 : w + h₁ - h₁ + (u - w) = u := by ring
    have ha3 : w + h₁ - h₂ = w + (h₁ - h₂) := by ring
    have ha4 : w + h₁ - h₂ + (u - w) = u + (h₁ - h₂) := by ring
    have ha5 : (u - w) * (ξ h₂ - ξ h₁) = (w - u) * (ξ h₁ - ξ h₂) := by ring
    rw [ha2, ha1, ha4, ha3, ha5]; push_cast; ring
  let N : ZMod q → ZMod q → ℕ := fun t r =>
    ((Finset.univ : Finset (ZMod q × ZMod q)).filter (fun p => p.1 - p.2 = t ∧ ξ p.1 - ξ p.2 = r)).card
  have hT_group : T = ∑ p : ZMod q × ZMod q, (N p.1 p.2 : ℝ) * ‖fSum q (fun w => f w * f (w + p.1)) p.2‖ ^ 2 := by
    rw [hT_eq, Fintype.sum_prod_type]
    calc ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ‖fSum q (fun w => f w * f (w + (h₁ - h₂))) (ξ h₁ - ξ h₂)‖ ^ 2
        = ∑ p : ZMod q × ZMod q, ∑ t : ZMod q, ∑ r : ZMod q,
            if p.1 - p.2 = t ∧ ξ p.1 - ξ p.2 = r then ‖fSum q (fun w => f w * f (w + t)) r‖ ^ 2 else 0 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
          rw [Finset.sum_eq_single (h₁ - h₂)]
          · rw [Finset.sum_eq_single (ξ h₁ - ξ h₂)]
            · simp
            · intro r _ hr; simp [hr.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro t _ ht
            exact Finset.sum_eq_zero fun r _ => if_neg fun h => ht h.1.symm
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = ∑ t : ZMod q, ∑ r : ZMod q, (N t r : ℝ) * ‖fSum q (fun w => f w * f (w + t)) r‖ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hN_sq_nat : ∑ p : ZMod q × ZMod q, (N p.1 p.2) ^ 2 =
      ((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧ ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ t r : ZMod q, (N t r) ^ 2 =
        ((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
          (fun x => x.1 - x.2.2.1 = t ∧ x.2.2.2 - x.2.1 = t ∧
            ξ x.1 - ξ x.2.2.1 = r ∧ ξ x.2.2.2 - ξ x.2.1 = r)).card := by
      intro t r
      rw [sq, ← Finset.card_product]
      refine Finset.card_bij (fun a _ => (a.1.1, a.2.2, a.1.2, a.2.1)) ?_ ?_ ?_
      · intro a ha
        simp only [N, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact ⟨ha.1.1, ha.2.1, ha.1.2, ha.2.2⟩
      · intro a _ b _ h
        simp only [Prod.mk.injEq] at h
        ext <;> simp [h]
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        refine ⟨((x.1, x.2.2.1), (x.2.2.2, x.2.1)), ?_, rfl⟩
        simp only [N, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨hx.1, hx.2.2.1⟩, ⟨hx.2.1, hx.2.2.2⟩⟩
    simp_rw [h1, Finset.card_filter]
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext t; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsimp : (∑ r : ZMod q, ∑ t : ZMod q,
        if x.1 - x.2.2.1 = t ∧ x.2.2.2 - x.2.1 = t ∧ ξ x.1 - ξ x.2.2.1 = r ∧ ξ x.2.2.2 - ξ x.2.1 = r then 1 else 0) =
        if x.1 + x.2.1 = x.2.2.1 + x.2.2.2 ∧ ξ x.1 + ξ x.2.1 = ξ x.2.2.1 + ξ x.2.2.2 then 1 else 0 := by
      by_cases hcond : x.1 + x.2.1 = x.2.2.1 + x.2.2.2 ∧ ξ x.1 + ξ x.2.1 = ξ x.2.2.1 + ξ x.2.2.2
      · rw [if_pos hcond]
        have ht : x.2.2.2 - x.2.1 = x.1 - x.2.2.1 := by linear_combination -hcond.1
        have hr : ξ x.2.2.2 - ξ x.2.1 = ξ x.1 - ξ x.2.2.1 := by linear_combination -hcond.2
        rw [Finset.sum_eq_single (ξ x.1 - ξ x.2.2.1)]
        · rw [Finset.sum_eq_single (x.1 - x.2.2.1)]
          · simp [ht, hr]
          · intro t _ hne; exact if_neg fun hc => hne hc.1.symm
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro r _ hne
          exact Finset.sum_eq_zero fun t _ => if_neg fun hc => hne hc.2.2.1.symm
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hcond]
        refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun t _ => if_neg fun hc => hcond ?_
        exact ⟨by linear_combination hc.1 - hc.2.1, by linear_combination hc.2.2.1 - hc.2.2.2⟩
    exact hsimp
  have hN_sq : ∑ p : ZMod q × ZMod q, (N p.1 p.2 : ℝ) ^ 2 =
      ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧ ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) := by
    exact_mod_cast hN_sq_nat
  have hl4_ub : ∑ p : ZMod q × ZMod q, (‖fSum q (fun w => f w * f (w + p.1)) p.2‖ ^ 2) ^ 2 ≤ (q : ℝ) ^ 5 := by
    rw [Fintype.sum_prod_type]
    calc ∑ t : ZMod q, ∑ r : ZMod q, (‖fSum q (fun w => f w * f (w + t)) r‖ ^ 2) ^ 2
        ≤ ∑ t : ZMod q, (q : ℝ) ^ 4 := Finset.sum_le_sum fun t _ => by
          have hgt : ∀ w, |f w * f (w + t)| ≤ 1 := fun w => by
            rw [abs_mul]; exact mul_le_one₀ (hf w) (abs_nonneg _) (hf (w + t))
          have h1 : ∑ r : ZMod q, (‖fSum q (fun w => f w * f (w + t)) r‖ ^ 2) ^ 2 ≤
              (q : ℝ) ^ 2 * ∑ r : ZMod q, ‖fSum q (fun w => f w * f (w + t)) r‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun r _ => ?_
            have hle := pow_le_pow_left₀ (norm_nonneg _) (norm_fSum_le q _ hgt r) 2
            nlinarith [sq_nonneg ‖fSum q (fun w => f w * f (w + t)) r‖]
          have h2 : ∑ r : ZMod q, ‖fSum q (fun w => f w * f (w + t)) r‖ ^ 2 ≤ (q : ℝ) ^ 2 := by
            rw [parseval_l2]
            have h3 : ∑ w : ZMod q, (f w * f (w + t)) ^ 2 ≤ (q : ℝ) := by
              calc ∑ w : ZMod q, (f w * f (w + t)) ^ 2 ≤ ∑ _w : ZMod q, (1 : ℝ) :=
                    Finset.sum_le_sum fun w _ => by have hw := hgt w; rw [abs_le] at hw; nlinarith
                _ = (q : ℝ) := by simp [ZMod.card q]
            nlinarith
          nlinarith [sq_nonneg (q : ℝ)]
      _ = (q : ℝ) ^ 5 := by simp [ZMod.card q]; ring
  have hCS2 : T ^ 2 ≤
      ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧ ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) *
      (q : ℝ) ^ 5 := by
    have hcs := cs_pair_finset (Finset.univ : Finset (ZMod q × ZMod q))
      (fun p => (N p.1 p.2 : ℝ)) (fun p => ‖fSum q (fun w => f w * f (w + p.1)) p.2‖ ^ 2)
    rw [← hT_group, hN_sq] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left hl4_ub (Nat.cast_nonneg _))
  have hT_nn : 0 ≤ T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS4 : S ^ 4 ≤ (q : ℝ) ^ 4 * T ^ 2 := by
    have h := pow_le_pow_left₀ (sq_nonneg S) hCS1 2
    nlinarith [show S ^ 4 = (S ^ 2) ^ 2 by ring, show ((q : ℝ) ^ 2 * T) ^ 2 = (q : ℝ) ^ 4 * T ^ 2 by ring]
  have hmul : (q : ℝ) ^ 4 * T ^ 2 ≤ (q : ℝ) ^ 9 *
      ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧ ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hCS2 (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 4)
    linarith [show (q : ℝ) ^ 4 *
      (((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧ ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) *
      (q : ℝ) ^ 5) = (q : ℝ) ^ 9 *
      ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧ ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) by ring]
  exact hS4.trans hmul

private lemma gowers_u4_energy_core (q : ℕ) [NeZero q] (f : ZMod q → ℝ) (ξ : ZMod q → ZMod q → ZMod q)
    (hf : ∀ x, |f x| ≤ 1) :
    (∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
      ‖fSum q (fun x => f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) (ξ h₁ h₂)‖ ^ 2) ^ 4 ≤
      (q : ℝ) ^ 12 *
        ∑ h₁ : ZMod q,
          ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
            (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
              ξ h₁ r.1 + ξ h₁ r.2.1 = ξ h₁ r.2.2.1 + ξ h₁ r.2.2.2)).card : ℕ) : ℝ) := by
  let S : ZMod q → ℝ := fun h₁ =>
    ∑ h₂ : ZMod q, ‖fSum q (fun x => f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) (ξ h₁ h₂)‖ ^ 2
  have hS_nn : ∀ h₁, 0 ≤ S h₁ := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hcs1 := cs_ones_finset (Finset.univ : Finset (ZMod q)) S
  have hcs2 := cs_ones_finset (Finset.univ : Finset (ZMod q)) (fun h₁ => (S h₁) ^ 2)
  have hcard : ((Finset.univ : Finset (ZMod q)).card : ℝ) = (q : ℝ) := by simp [ZMod.card q]
  rw [hcard] at hcs1 hcs2
  have hpow4 : (∑ h₁ : ZMod q, S h₁) ^ 4 ≤ (q : ℝ) ^ 3 * ∑ h₁ : ZMod q, (S h₁) ^ 4 := by
    have h1 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    have h2 : ((q : ℝ) * ∑ h₁ : ZMod q, (S h₁) ^ 2) ^ 2 = (q : ℝ) ^ 2 * (∑ h₁ : ZMod q, (S h₁) ^ 2) ^ 2 := by ring
    have h3 : ∑ h₁ : ZMod q, ((S h₁) ^ 2) ^ 2 = ∑ h₁ : ZMod q, (S h₁) ^ 4 :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [h3] at hcs2
    have h4 := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg (q : ℝ))
    nlinarith [show (∑ h₁ : ZMod q, S h₁) ^ 4 = ((∑ h₁ : ZMod q, S h₁) ^ 2) ^ 2 by ring]
  have hfib : ∀ h₁ : ZMod q, (S h₁) ^ 4 ≤ (q : ℝ) ^ 9 *
      ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ h₁ r.1 + ξ h₁ r.2.1 = ξ h₁ r.2.2.1 + ξ h₁ r.2.2.2)).card : ℕ) : ℝ) := by
    intro h₁
    let g : ZMod q → ℝ := fun x => f x * f (x + h₁)
    have hg : ∀ x, |g x| ≤ 1 := fun x => by
      dsimp only [g]; rw [abs_mul]; exact mul_le_one₀ (hf x) (abs_nonneg _) (hf (x + h₁))
    have hcore := gowers_u3_energy_core q g (ξ h₁) hg
    have heq : S h₁ = ∑ h₂ : ZMod q, ‖fSum q (fun x => g x * g (x + h₂)) (ξ h₁ h₂)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun h₂ _ => ?_
      congr 2
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [g]
      have harg : x + h₂ + h₁ = x + h₁ + h₂ := by ring
      rw [harg]; push_cast; ring
    rw [heq]; exact hcore
  let E4 : ℝ := ∑ h₁ : ZMod q,
    ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
      (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
        ξ h₁ r.1 + ξ h₁ r.2.1 = ξ h₁ r.2.2.1 + ξ h₁ r.2.2.2)).card : ℕ) : ℝ)
  have hsum_fib : ∑ h₁ : ZMod q, (S h₁) ^ 4 ≤ (q : ℝ) ^ 9 * E4 := by
    dsimp only [E4]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun h₁ _ => hfib h₁
  have hmul := mul_le_mul_of_nonneg_left hsum_fib (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 3)
  have h12 : (q : ℝ) ^ 3 * ((q : ℝ) ^ 9 * E4) = (q : ℝ) ^ 12 * E4 := by ring
  exact hpow4.trans (hmul.trans h12.le)

private lemma gowers_u3_energy_subset (q : ℕ) [NeZero q] (f : ZMod q → ℝ) (ξ : ZMod q → ZMod q)
    (U : Finset (ZMod q)) (hf : ∀ x, |f x| ≤ 1) :
    (∑ h ∈ U, ‖fSum q (fun x => f x * f (x + h)) (ξ h)‖ ^ 2) ^ 4 ≤
      (q : ℝ) ^ 9 *
        ((((U ×ˢ U) ×ˢ (U ×ˢ U)).filter fun t =>
          t.1.1 + t.1.2 = t.2.1 + t.2.2 ∧
            ξ t.1.1 + ξ t.1.2 = ξ t.2.1 + ξ t.2.2).card : ℝ) := by
  classical
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  let indU : ZMod q → ℝ := fun h => if h ∈ U then 1 else 0
  let S : ℝ := ∑ h ∈ U, ‖fSum q (fun x => f x * f (x + h)) (ξ h)‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS_ind : S = ∑ h : ZMod q, indU h * ‖fSum q (fun x => f x * f (x + h)) (ξ h)‖ ^ 2 := by
    dsimp only [S, indU]
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  let innerC : ZMod q → ZMod q → ℂ := fun d z =>
    ∑ x : ZMod q, ((indU (z - x) * (f x * f (x + d)) : ℝ) : ℂ) * eChar q (-(d * ξ (z - x)))
  have hS_cast : (S : ℂ) =
      ∑ d : ZMod q, ∑ z : ZMod q, ((f z * f (z + d) : ℝ) : ℂ) * innerC d z := by
    rw [hS_ind]
    dsimp only [innerC]
    push_cast
    simp_rw [norm_sq_fSum_cast]
    have h1 : ∀ h : ZMod q, (indU h : ℂ) * ∑ x : ZMod q, ∑ y : ZMod q,
        ((f x * f (x + h) * (f y * f (y + h)) : ℝ) : ℂ) * eChar q ((x - y) * ξ h) =
        ∑ d : ZMod q, ∑ x : ZMod q,
          ((indU h * (f x * f (x + h) * (f (x + d) * f (x + d + h))) : ℝ) : ℂ) * eChar q (-(d * ξ h)) := by
      intro h
      rw [Finset.mul_sum]
      have hre : ∀ x : ZMod q, (indU h : ℂ) * ∑ y : ZMod q,
          ((f x * f (x + h) * (f y * f (y + h)) : ℝ) : ℂ) * eChar q ((x - y) * ξ h) =
          ∑ d : ZMod q,
            ((indU h * (f x * f (x + h) * (f (x + d) * f (x + d + h))) : ℝ) : ℂ) * eChar q (-(d * ξ h)) := by
        intro x
        rw [Finset.mul_sum]
        rw [← Fintype.sum_equiv (Equiv.addLeft x)
          (fun d => (indU h : ℂ) * (((f x * f (x + h) * (f (x + d) * f (x + d + h)) : ℝ) : ℂ) * eChar q ((x - (x + d)) * ξ h)))
          (fun y => (indU h : ℂ) * (((f x * f (x + h) * (f y * f (y + h)) : ℝ) : ℂ) * eChar q ((x - y) * ξ h)))
          (fun _ => rfl)]
        refine Finset.sum_congr rfl fun d _ => ?_
        have hx : (x - (x + d)) * ξ h = -(d * ξ h) := by ring
        rw [hx]; push_cast; ring
      simp_rw [hre]; rw [Finset.sum_comm]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    have h2 : ∀ x : ZMod q, ∑ h : ZMod q,
        ((indU h * (f x * f (x + h) * (f (x + d) * f (x + d + h))) : ℝ) : ℂ) * eChar q (-(d * ξ h)) =
        ∑ z : ZMod q,
          ((f z * f (z + d) : ℝ) : ℂ) * (((indU (z - x) * (f x * f (x + d)) : ℝ) : ℂ) * eChar q (-(d * ξ (z - x)))) := by
      intro x
      rw [← Fintype.sum_equiv (Equiv.subRight x)
        (fun z => ((indU (z - x) * (f x * f (x + (z - x)) * (f (x + d) * f (x + d + (z - x)))) : ℝ) : ℂ) * eChar q (-(d * ξ (z - x))))
        (fun h => ((indU h * (f x * f (x + h) * (f (x + d) * f (x + d + h))) : ℝ) : ℂ) * eChar q (-(d * ξ h)))
        (fun _ => rfl)]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hz1 : x + (z - x) = z := by ring
      have hz2 : x + d + (z - x) = z + d := by ring
      rw [hz1, hz2]; push_cast; ring
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => by push_cast; rw [Finset.mul_sum]
  let T : ℝ := ∑ d : ZMod q, ∑ z : ZMod q, ‖innerC d z‖ ^ 2
  have hS_le : S ≤ ∑ p : ZMod q × ZMod q, ‖innerC p.1 p.2‖ := by
    have hnorm : S = ‖(S : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS_nn]
    rw [hnorm, hS_cast, Fintype.sum_prod_type]
    calc ‖∑ d : ZMod q, ∑ z : ZMod q, ((f z * f (z + d) : ℝ) : ℂ) * innerC d z‖
        ≤ ∑ d : ZMod q, ‖∑ z : ZMod q, ((f z * f (z + d) : ℝ) : ℂ) * innerC d z‖ := norm_sum_le _ _
      _ ≤ ∑ d : ZMod q, ∑ z : ZMod q, ‖((f z * f (z + d) : ℝ) : ℂ) * innerC d z‖ :=
          Finset.sum_le_sum fun d _ => norm_sum_le _ _
      _ ≤ ∑ d : ZMod q, ∑ z : ZMod q, ‖innerC d z‖ :=
          Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun z _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hf2 : |f z * f (z + d)| ≤ 1 := by
              rw [abs_mul]; exact mul_le_one₀ (hf z) (abs_nonneg _) (hf (z + d))
            nlinarith [norm_nonneg (innerC d z)]
  have hCS1 : S ^ 2 ≤ (q : ℝ) ^ 2 * T := by
    have hsq := pow_le_pow_left₀ hS_nn hS_le 2
    have hcs := cs_ones_finset (Finset.univ : Finset (ZMod q × ZMod q)) (fun p => ‖innerC p.1 p.2‖)
    have hcard : ((Finset.univ : Finset (ZMod q × ZMod q)).card : ℝ) = (q : ℝ) ^ 2 := by
      simp [Finset.card_univ, Fintype.card_prod, ZMod.card q, sq]
    rw [hcard] at hcs
    simp_rw [Fintype.sum_prod_type] at hsq hcs
    exact hsq.trans hcs
  have hT_eq : T = ∑ h₁ ∈ U, ∑ h₂ ∈ U,
      ‖fSum q (fun w => f w * f (w + (h₁ - h₂))) (ξ h₁ - ξ h₂)‖ ^ 2 := by
    apply Complex.ofReal_injective
    dsimp only [T]
    push_cast
    have hinner_sq : ∀ d z : ZMod q, ((‖innerC d z‖ : ℂ) ^ 2) =
        ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
          ((indU h₁ * indU h₂ * (f (z - h₁) * f (z - h₁ + d) * (f (z - h₂) * f (z - h₂ + d))) : ℝ) : ℂ) *
          eChar q (d * (ξ h₂ - ξ h₁)) := by
      intro d z
      have hmc : ((‖innerC d z‖ : ℂ) ^ 2) = innerC d z * starRingEnd ℂ (innerC d z) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hmc]
      dsimp only [innerC]
      rw [map_sum, Finset.sum_mul]
      rw [← Fintype.sum_equiv (Equiv.subLeft z)
        (fun h₁ => ((indU (z - (z - h₁)) * (f (z - h₁) * f (z - h₁ + d)) : ℝ) : ℂ) * eChar q (-(d * ξ (z - (z - h₁)))) *
          ∑ x' : ZMod q, starRingEnd ℂ (((indU (z - x') * (f x' * f (x' + d)) : ℝ) : ℂ) * eChar q (-(d * ξ (z - x')))))
        (fun x => ((indU (z - x) * (f x * f (x + d)) : ℝ) : ℂ) * eChar q (-(d * ξ (z - x))) *
          ∑ x' : ZMod q, starRingEnd ℂ (((indU (z - x') * (f x' * f (x' + d)) : ℝ) : ℂ) * eChar q (-(d * ξ (z - x')))))
        (fun _ => rfl)]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.mul_sum]
      rw [← Fintype.sum_equiv (Equiv.subLeft z)
        (fun h₂ => ((indU (z - (z - h₁)) * (f (z - h₁) * f (z - h₁ + d)) : ℝ) : ℂ) * eChar q (-(d * ξ (z - (z - h₁)))) *
          starRingEnd ℂ (((indU (z - (z - h₂)) * (f (z - h₂) * f (z - h₂ + d)) : ℝ) : ℂ) * eChar q (-(d * ξ (z - (z - h₂))))))
        (fun x' => ((indU (z - (z - h₁)) * (f (z - h₁) * f (z - h₁ + d)) : ℝ) : ℂ) * eChar q (-(d * ξ (z - (z - h₁)))) *
          starRingEnd ℂ (((indU (z - x') * (f x' * f (x' + d)) : ℝ) : ℂ) * eChar q (-(d * ξ (z - x')))))
        (fun _ => rfl)]
      refine Finset.sum_congr rfl fun h₂ _ => ?_
      rw [map_mul, Complex.conj_ofReal, conj_eChar, sub_sub_cancel, sub_sub_cancel]
      have he : eChar q (-(d * ξ h₁)) * eChar q (-( -(d * ξ h₂))) = eChar q (d * (ξ h₂ - ξ h₁)) := by
        rw [← eChar_add]; congr 1; ring
      push_cast
      linear_combination ((indU h₁ : ℂ) * (indU h₂ : ℂ) * (f (z - h₁) : ℂ) * (f (z - h₁ + d) : ℂ) * (f (z - h₂) : ℂ) * (f (z - h₂ + d) : ℂ)) * he
    simp_rw [hinner_sq]
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext z; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    have hfilt : ∑ h₁ : ZMod q, ∑ z : ZMod q, ∑ d : ZMod q, ∑ h₂ : ZMod q,
          ((indU h₁ * indU h₂ * (f (z - h₁) * f (z - h₁ + d) * (f (z - h₂) * f (z - h₂ + d))) : ℝ) : ℂ) *
          eChar q (d * (ξ h₂ - ξ h₁)) =
        ∑ h₁ ∈ U, ∑ h₂ ∈ U, ∑ z : ZMod q, ∑ d : ZMod q,
          ((f (z - h₁) * f (z - h₁ + d) * (f (z - h₂) * f (z - h₂ + d)) : ℝ) : ℂ) *
          eChar q (d * (ξ h₂ - ξ h₁)) := by
      have h1 : ∀ h₁ : ZMod q, ∑ z : ZMod q, ∑ d : ZMod q, ∑ h₂ : ZMod q,
            ((indU h₁ * indU h₂ * (f (z - h₁) * f (z - h₁ + d) * (f (z - h₂) * f (z - h₂ + d))) : ℝ) : ℂ) *
            eChar q (d * (ξ h₂ - ξ h₁)) =
          (indU h₁ : ℂ) * ∑ h₂ ∈ U, ∑ z : ZMod q, ∑ d : ZMod q,
            ((f (z - h₁) * f (z - h₁ + d) * (f (z - h₂) * f (z - h₂ + d)) : ℝ) : ℂ) *
            eChar q (d * (ξ h₂ - ξ h₁)) := by
        intro h₁
        conv_lhs => arg 2; ext z; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        rw [Finset.mul_sum]
        have hstep : ∀ h₂ : ZMod q, ∑ z : ZMod q, ∑ d : ZMod q,
              ((indU h₁ * indU h₂ * (f (z - h₁) * f (z - h₁ + d) * (f (z - h₂) * f (z - h₂ + d))) : ℝ) : ℂ) *
              eChar q (d * (ξ h₂ - ξ h₁)) =
            (indU h₂ : ℂ) * ((indU h₁ : ℂ) * ∑ z : ZMod q, ∑ d : ZMod q,
              ((f (z - h₁) * f (z - h₁ + d) * (f (z - h₂) * f (z - h₂ + d)) : ℝ) : ℂ) *
              eChar q (d * (ξ h₂ - ξ h₁))) := by
          intro h₂
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => by push_cast; ring
        simp_rw [hstep]
        dsimp only [indU]
        simp_rw [apply_ite (Complex.ofReal), Complex.ofReal_one, Complex.ofReal_zero, ite_mul, one_mul, zero_mul]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp_rw [h1]
      dsimp only [indU]
      simp_rw [apply_ite (Complex.ofReal), Complex.ofReal_one, Complex.ofReal_zero, ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hfilt]
    refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
    rw [norm_sq_fSum_cast]
    rw [← Fintype.sum_equiv (Equiv.addRight h₁)
      (fun w => ∑ d : ZMod q, ((f (w + h₁ - h₁) * f (w + h₁ - h₁ + d) * (f (w + h₁ - h₂) * f (w + h₁ - h₂ + d)) : ℝ) : ℂ) * eChar q (d * (ξ h₂ - ξ h₁)))
      (fun z => ∑ d : ZMod q, ((f (z - h₁) * f (z - h₁ + d) * (f (z - h₂) * f (z - h₂ + d)) : ℝ) : ℂ) * eChar q (d * (ξ h₂ - ξ h₁)))
      (fun _ => rfl)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Fintype.sum_equiv (Equiv.subRight w)
      (fun u => ((f (w + h₁ - h₁) * f (w + h₁ - h₁ + (u - w)) * (f (w + h₁ - h₂) * f (w + h₁ - h₂ + (u - w))) : ℝ) : ℂ) * eChar q ((u - w) * (ξ h₂ - ξ h₁)))
      (fun d => ((f (w + h₁ - h₁) * f (w + h₁ - h₁ + d) * (f (w + h₁ - h₂) * f (w + h₁ - h₂ + d)) : ℝ) : ℂ) * eChar q (d * (ξ h₂ - ξ h₁)))
      (fun _ => rfl)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have ha1 : w + h₁ - h₁ = w := by ring
    have ha2 : w + h₁ - h₁ + (u - w) = u := by ring
    have ha3 : w + h₁ - h₂ = w + (h₁ - h₂) := by ring
    have ha4 : w + h₁ - h₂ + (u - w) = u + (h₁ - h₂) := by ring
    have ha5 : (u - w) * (ξ h₂ - ξ h₁) = (w - u) * (ξ h₁ - ξ h₂) := by ring
    rw [ha2, ha1, ha4, ha3, ha5]; push_cast; ring
  let N : ZMod q → ZMod q → ℕ := fun t r =>
    ((U ×ˢ U).filter (fun p => p.1 - p.2 = t ∧ ξ p.1 - ξ p.2 = r)).card
  have hT_group : T = ∑ p : ZMod q × ZMod q, (N p.1 p.2 : ℝ) * ‖fSum q (fun w => f w * f (w + p.1)) p.2‖ ^ 2 := by
    rw [hT_eq, Fintype.sum_prod_type]
    calc ∑ h₁ ∈ U, ∑ h₂ ∈ U, ‖fSum q (fun w => f w * f (w + (h₁ - h₂))) (ξ h₁ - ξ h₂)‖ ^ 2
        = ∑ p ∈ U ×ˢ U, ∑ t : ZMod q, ∑ r : ZMod q,
            if p.1 - p.2 = t ∧ ξ p.1 - ξ p.2 = r then ‖fSum q (fun w => f w * f (w + t)) r‖ ^ 2 else 0 := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
          rw [Finset.sum_eq_single (h₁ - h₂)]
          · rw [Finset.sum_eq_single (ξ h₁ - ξ h₂)]
            · simp
            · intro r _ hr; simp [hr.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro t _ ht; exact Finset.sum_eq_zero fun r _ => if_neg fun h => ht h.1.symm
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = ∑ t : ZMod q, ∑ r : ZMod q, (N t r : ℝ) * ‖fSum q (fun w => f w * f (w + t)) r‖ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hN_sq_nat : ∑ p : ZMod q × ZMod q, (N p.1 p.2) ^ 2 =
      (((U ×ˢ U) ×ˢ (U ×ˢ U)).filter fun t =>
        t.1.1 + t.1.2 = t.2.1 + t.2.2 ∧ ξ t.1.1 + ξ t.1.2 = ξ t.2.1 + ξ t.2.2).card := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ t r : ZMod q, (N t r) ^ 2 =
        (((U ×ˢ U) ×ˢ (U ×ˢ U)).filter
          (fun x => x.1.1 - x.2.1 = t ∧ x.2.2 - x.1.2 = t ∧
            ξ x.1.1 - ξ x.2.1 = r ∧ ξ x.2.2 - ξ x.1.2 = r)).card := by
      intro t r
      rw [sq, ← Finset.card_product]
      refine Finset.card_bij (fun a _ => ((a.1.1, a.2.2), (a.1.2, a.2.1))) ?_ ?_ ?_
      · intro a ha
        simp only [N, Finset.mem_product, Finset.mem_filter] at ha ⊢
        exact ⟨⟨⟨ha.1.1.1, ha.2.1.2⟩, ⟨ha.1.1.2, ha.2.1.1⟩⟩, ha.1.2.1, ha.2.2.1, ha.1.2.2, ha.2.2.2⟩
      · intro a _ b _ h
        simp only [Prod.mk.injEq] at h
        ext <;> simp [h]
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_product] at hx
        refine ⟨((x.1.1, x.2.1), (x.2.2, x.1.2)), ?_, rfl⟩
        simp only [N, Finset.mem_product, Finset.mem_filter]
        exact ⟨⟨⟨hx.1.1.1, hx.1.2.1⟩, hx.2.1, hx.2.2.2.1⟩, ⟨⟨hx.1.2.2, hx.1.1.2⟩, hx.2.2.1, hx.2.2.2.2⟩⟩
    simp_rw [h1, Finset.card_filter]
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext t; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsimp : (∑ r : ZMod q, ∑ t : ZMod q,
        if x.1.1 - x.2.1 = t ∧ x.2.2 - x.1.2 = t ∧ ξ x.1.1 - ξ x.2.1 = r ∧ ξ x.2.2 - ξ x.1.2 = r
        then (1 : ℕ) else 0) =
        if x.1.1 + x.1.2 = x.2.1 + x.2.2 ∧ ξ x.1.1 + ξ x.1.2 = ξ x.2.1 + ξ x.2.2 then 1 else 0 := by
      rw [Finset.sum_eq_single (ξ x.1.1 - ξ x.2.1)]
      · rw [Finset.sum_eq_single (x.1.1 - x.2.1)]
        · have hiff : (x.1.1 - x.2.1 = x.1.1 - x.2.1 ∧ x.2.2 - x.1.2 = x.1.1 - x.2.1 ∧
              ξ x.1.1 - ξ x.2.1 = ξ x.1.1 - ξ x.2.1 ∧ ξ x.2.2 - ξ x.1.2 = ξ x.1.1 - ξ x.2.1) ↔
              (x.1.1 + x.1.2 = x.2.1 + x.2.2 ∧ ξ x.1.1 + ξ x.1.2 = ξ x.2.1 + ξ x.2.2) := by
            constructor
            · rintro ⟨_, h1, _, h2⟩
              exact ⟨by linear_combination -h1, by linear_combination -h2⟩
            · rintro ⟨h1, h2⟩
              exact ⟨rfl, by linear_combination -h1, rfl, by linear_combination -h2⟩
          exact if_congr hiff rfl rfl
        · intro t _ ht; exact if_neg fun h => ht h.1.symm
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro r _ hr; exact Finset.sum_eq_zero fun t _ => if_neg fun h => hr h.2.2.1.symm
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hsimp
  have h4th : ∑ p : ZMod q × ZMod q, (‖fSum q (fun w => f w * f (w + p.1)) p.2‖ ^ 2) ^ 2 ≤ (q : ℝ) ^ 5 := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ t : ZMod q, ∑ r : ZMod q, (‖fSum q (fun w => f w * f (w + t)) r‖ ^ 2) ^ 2 ≤ (q : ℝ) ^ 4 := by
      intro t
      have hpars := parseval_l2 q (fun w => f w * f (w + t))
      have hmax : ∀ r : ZMod q, ‖fSum q (fun w => f w * f (w + t)) r‖ ^ 2 ≤ (q : ℝ) ^ 2 := by
        intro r
        have hle : ‖fSum q (fun w => f w * f (w + t)) r‖ ≤ (q : ℝ) := by
          dsimp only [fSum]
          calc ‖∑ w : ZMod q, ((f w * f (w + t) : ℝ) : ℂ) * eChar q (w * r)‖
              ≤ ∑ w : ZMod q, ‖((f w * f (w + t) : ℝ) : ℂ) * eChar q (w * r)‖ := norm_sum_le _ _
            _ ≤ ∑ _w : ZMod q, (1 : ℝ) := Finset.sum_le_sum fun w _ => by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_eChar, mul_one, abs_mul]
                exact mul_le_one₀ (hf w) (abs_nonneg _) (hf (w + t))
            _ = (q : ℝ) := by simp [ZMod.card q]
        nlinarith [norm_nonneg (fSum q (fun w => f w * f (w + t)) r)]
      calc ∑ r : ZMod q, (‖fSum q (fun w => f w * f (w + t)) r‖ ^ 2) ^ 2
          ≤ ∑ r : ZMod q, (q : ℝ) ^ 2 * ‖fSum q (fun w => f w * f (w + t)) r‖ ^ 2 :=
            Finset.sum_le_sum fun r _ => by nlinarith [hmax r, sq_nonneg ‖fSum q (fun w => f w * f (w + t)) r‖]
        _ = (q : ℝ) ^ 2 * ∑ r : ZMod q, ‖fSum q (fun w => f w * f (w + t)) r‖ ^ 2 := (Finset.mul_sum ..).symm
        _ = (q : ℝ) ^ 2 * ((q : ℝ) * ∑ w : ZMod q, (f w * f (w + t)) ^ 2) := by rw [hpars]
        _ ≤ (q : ℝ) ^ 2 * ((q : ℝ) * (q : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hqpos.le) (sq_nonneg _)
            calc ∑ w : ZMod q, (f w * f (w + t)) ^ 2 ≤ ∑ _w : ZMod q, (1 : ℝ) :=
                  Finset.sum_le_sum fun w _ => by
                    have h1 : |f w * f (w + t)| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ (hf w) (abs_nonneg _) (hf (w + t))
                    rw [← sq_abs]; nlinarith [abs_nonneg (f w * f (w + t))]
              _ = (q : ℝ) := by simp [ZMod.card q]
        _ = (q : ℝ) ^ 4 := by ring
    calc ∑ t : ZMod q, ∑ r : ZMod q, (‖fSum q (fun w => f w * f (w + t)) r‖ ^ 2) ^ 2
        ≤ ∑ _t : ZMod q, (q : ℝ) ^ 4 := Finset.sum_le_sum fun t _ => h1 t
      _ = (q : ℝ) ^ 5 := by simp [ZMod.card q]; ring
  have hCS2 : T ^ 2 ≤ (q : ℝ) ^ 5 *
      ((((U ×ˢ U) ×ˢ (U ×ˢ U)).filter fun t =>
        t.1.1 + t.1.2 = t.2.1 + t.2.2 ∧ ξ t.1.1 + ξ t.1.2 = ξ t.2.1 + ξ t.2.2).card : ℝ) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod q × ZMod q))
      (fun p => (N p.1 p.2 : ℝ)) (fun p => ‖fSum q (fun w => f w * f (w + p.1)) p.2‖ ^ 2)
    rw [← hT_group] at hcs
    have hN_cast : ∑ p : ZMod q × ZMod q, (N p.1 p.2 : ℝ) ^ 2 =
        ((((U ×ˢ U) ×ˢ (U ×ˢ U)).filter fun t =>
          t.1.1 + t.1.2 = t.2.1 + t.2.2 ∧ ξ t.1.1 + ξ t.1.2 = ξ t.2.1 + ξ t.2.2).card : ℝ) := by
      exact_mod_cast hN_sq_nat
    rw [hN_cast] at hcs
    calc T ^ 2 ≤ ((((U ×ˢ U) ×ˢ (U ×ˢ U)).filter fun t =>
            t.1.1 + t.1.2 = t.2.1 + t.2.2 ∧ ξ t.1.1 + ξ t.1.2 = ξ t.2.1 + ξ t.2.2).card : ℝ) *
            ∑ p : ZMod q × ZMod q, (‖fSum q (fun w => f w * f (w + p.1)) p.2‖ ^ 2) ^ 2 := hcs
      _ ≤ ((((U ×ˢ U) ×ˢ (U ×ˢ U)).filter fun t =>
            t.1.1 + t.1.2 = t.2.1 + t.2.2 ∧ ξ t.1.1 + ξ t.1.2 = ξ t.2.1 + ξ t.2.2).card : ℝ) * (q : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_left h4th (Nat.cast_nonneg _)
      _ = _ := by ring
  have hS4 : S ^ 4 ≤ (q : ℝ) ^ 4 * T ^ 2 := by
    have h1 := pow_le_pow_left₀ (sq_nonneg S) hCS1 2
    linarith [show S ^ 4 = (S ^ 2) ^ 2 by ring, show ((q : ℝ) ^ 2 * T) ^ 2 = (q : ℝ) ^ 4 * T ^ 2 by ring]
  have hcomb : S ^ 4 ≤ (q : ℝ) ^ 9 *
      ((((U ×ˢ U) ×ˢ (U ×ˢ U)).filter fun t =>
        t.1.1 + t.1.2 = t.2.1 + t.2.2 ∧ ξ t.1.1 + ξ t.1.2 = ξ t.2.1 + ξ t.2.2).card : ℝ) := by
    have h2 := mul_le_mul_of_nonneg_left hCS2 (pow_nonneg hqpos.le 4)
    linarith [show (q : ℝ) ^ 4 * ((q : ℝ) ^ 5 * ((((U ×ˢ U) ×ˢ (U ×ˢ U)).filter fun t =>
        t.1.1 + t.1.2 = t.2.1 + t.2.2 ∧ ξ t.1.1 + ξ t.1.2 = ξ t.2.1 + ξ t.2.2).card : ℝ)) =
      (q : ℝ) ^ 9 * ((((U ×ˢ U) ×ˢ (U ×ˢ U)).filter fun t =>
        t.1.1 + t.1.2 = t.2.1 + t.2.2 ∧ ξ t.1.1 + ξ t.1.2 = ξ t.2.1 + ξ t.2.2).card : ℝ) by ring]
  exact hcomb

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R1_H2_R1.H3 := by
  classical
  intro p hp f hf
  dsimp only
  intro ξ η hη hsum
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let U : Finset (ZMod p) := Finset.univ.filter (fun h =>
    (η / 2) * (p : ℝ) ^ 2 ≤ ‖fSum p (fun x => f x * f (x + h)) (ξ h)‖ ^ 2)
  refine ⟨U, fun h hh => (Finset.mem_filter.mp hh).2, ?_⟩
  have hcomp : ∑ h ∈ Finset.univ \ U, ‖fSum p (fun x => f x * f (x + h)) (ξ h)‖ ^ 2 ≤
      (η / 2) * (p : ℝ) ^ 3 := by
    calc ∑ h ∈ Finset.univ \ U, ‖fSum p (fun x => f x * f (x + h)) (ξ h)‖ ^ 2
        ≤ ∑ _h ∈ Finset.univ \ U, (η / 2) * (p : ℝ) ^ 2 := Finset.sum_le_sum fun h hh => by
          have hnot : h ∉ U := (Finset.mem_sdiff.mp hh).2
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
          exact hnot.le
      _ = ((Finset.univ \ U).card : ℝ) * ((η / 2) * (p : ℝ) ^ 2) := by simp
      _ ≤ (p : ℝ) * ((η / 2) * (p : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_le_univ _).trans_eq (ZMod.card p)
      _ = (η / 2) * (p : ℝ) ^ 3 := by ring
  have hsplit : ∑ h ∈ U, ‖fSum p (fun x => f x * f (x + h)) (ξ h)‖ ^ 2 +
      ∑ h ∈ Finset.univ \ U, ‖fSum p (fun x => f x * f (x + h)) (ξ h)‖ ^ 2 =
      ∑ h : ZMod p, ‖fSum p (fun x => f x * f (x + h)) (ξ h)‖ ^ 2 := by
    rw [add_comm]
    exact Finset.sum_sdiff (Finset.subset_univ U)
  have hSU : (η / 2) * (p : ℝ) ^ 3 ≤ ∑ h ∈ U, ‖fSum p (fun x => f x * f (x + h)) (ξ h)‖ ^ 2 := by
    have hsum' : η * (p : ℝ) ^ 3 ≤ ∑ h : ZMod p, ‖fSum p (fun x => f x * f (x + h)) (ξ h)‖ ^ 2 := hsum
    linarith
  have hen := gowers_u3_energy_subset p f ξ U hf
  have hpow4 : ((η / 2) * (p : ℝ) ^ 3) ^ 4 ≤
      (∑ h ∈ U, ‖fSum p (fun x => f x * f (x + h)) (ξ h)‖ ^ 2) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hSU 4
  have hmul : (p : ℝ) ^ 9 * ((η ^ 4 / 16) * (p : ℝ) ^ 3) ≤
      (p : ℝ) ^ 9 * ((((U ×ˢ U) ×ˢ (U ×ˢ U)).filter fun t =>
        t.1.1 + t.1.2 = t.2.1 + t.2.2 ∧ ξ t.1.1 + ξ t.1.2 = ξ t.2.1 + ξ t.2.2).card : ℝ) := by
    linarith [hpow4.trans hen, show ((η / 2) * (p : ℝ) ^ 3) ^ 4 = (p : ℝ) ^ 9 * ((η ^ 4 / 16) * (p : ℝ) ^ 3) by ring]
  exact le_of_mul_le_mul_left hmul (pow_pos hppos 9)

end W70P_Erdos142_variantslowerR1H2R3H1R2H1R3H2R2H1R1H2R1H3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R1_H2_R1.H3 :=
  W70P_Erdos142_variantslowerR1H2R3H1R2H1R3H2R2H1R1H2R1H3.sol
