import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R3
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R3.H2.R2.H1.R3.H3

Gowers additive energy lower bound for the popular derivative-spectrum graph on `ZMod p`:
1. Define the popular shift set `U := {h : ZMod p | (η / 2) * p ^ 2 ≤ ‖fhat (g1 h) (ξ h)‖ ^ 2}`.
   By Markov, `S := ∑ h ∈ U, ‖fhat (g1 h) (ξ h)‖ ^ 2 ≥ (η / 2) * p ^ 3`.
2. Rewriting `S` by substituting `x = y + k` and applying the triangle inequality + Cauchy-Schwarz
   over `(y, k) ∈ ZMod p × ZMod p` gives `S ^ 2 ≤ p ^ 2 * ∑ y, ∑ k, ‖B y k‖ ^ 2`.
3. Expanding `∑ y, ∑ k, ‖B y k‖ ^ 2` and reindexing `(u, v) = (y + h₁, y + k + h₁)` yields
   `∑ h₁ ∈ U, ∑ h₂ ∈ U, ‖fhat (g1 (h₂ - h₁)) (ξ h₁ - ξ h₂)‖ ^ 2 = ∑ dr, N dr * Φ dr`.
4. A second Cauchy-Schwarz over `dr ∈ ZMod p × ZMod p` together with Parseval
   `∑ d, ∑ r, (Φ (d, r)) ^ 2 ≤ p ^ 5` yields `S ^ 4 ≤ p ^ 9 * E(U, ξ)`, whence
   `(η ^ 4 / 16) * p ^ 3 ≤ E(U, ξ)`.
-/

namespace OMA.Proof_Erdos142_Up95052_H3

open Finset
open scoped BigOperators Classical

private noncomputable def eChar {p : ℕ} (a : ZMod p) : ℂ :=
  Complex.exp (2 * ↑Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))

private noncomputable def fhat {p : ℕ} [Fact p.Prime] (φ : ZMod p → ℝ) (r : ZMod p) : ℂ :=
  ∑ x : ZMod p, ((φ x : ℝ) : ℂ) * eChar (x * r)

private lemma eChar_zero {p : ℕ} : eChar (0 : ZMod p) = 1 := by
  simp [eChar]

private lemma eChar_add {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    eChar (a + b) = eChar a * eChar b := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hmod : (a + b).val + p * ((a.val + b.val) / p) = a.val + b.val := by
    rw [ZMod.val_add]
    exact Nat.mod_add_div (a.val + b.val) p
  have hcast : (((a + b).val : ℕ) : ℂ) + (p : ℂ) * (((a.val + b.val) / p : ℕ) : ℂ) =
      ((a.val : ℕ) : ℂ) + ((b.val : ℕ) : ℂ) := by
    exact_mod_cast hmod
  dsimp only [eChar]
  rw [← Complex.exp_add]
  have hexp : 2 * ↑Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) +
      2 * ↑Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ) =
      2 * ↑Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (p : ℂ) +
      (((a.val + b.val) / p : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    rw [← add_div, ← mul_add, ← hcast, mul_add, add_div,
      show 2 * ↑Real.pi * Complex.I * ((p : ℂ) * (((a.val + b.val) / p : ℕ) : ℂ)) / (p : ℂ) =
        (((a.val + b.val) / p : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) * ((p : ℂ) / (p : ℂ)) by ring,
      div_self hp0, mul_one]
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

private lemma star_eChar {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    starRingEnd ℂ (eChar a) = eChar (-a) := by
  have hmul : eChar a * starRingEnd ℂ (eChar a) = 1 := by
    dsimp only [eChar]
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have hconj : starRingEnd ℂ (2 * ↑Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) =
        -(2 * ↑Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) := by
      rw [map_div₀, map_mul, map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        map_natCast, map_natCast]
      ring
    rw [hconj, add_neg_cancel, Complex.exp_zero]
  have hmul2 : eChar a * eChar (-a) = 1 := by
    rw [← eChar_add, add_neg_cancel, eChar_zero]
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) (hmul.trans hmul2.symm)

private lemma norm_sq_cast {z : ℂ} : ((‖z‖ : ℂ) ^ 2) = z * starRingEnd ℂ z := by
  rw [← Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma norm_eChar {p : ℕ} [Fact p.Prime] (a : ZMod p) : ‖eChar a‖ = 1 := by
  have hsq : ((‖eChar a‖ : ℂ) ^ 2) = 1 := by
    rw [norm_sq_cast, star_eChar, ← eChar_add, add_neg_cancel, eChar_zero]
  have hsqR : ‖eChar a‖ ^ 2 = 1 := by exact_mod_cast hsq
  nlinarith [norm_nonneg (eChar a)]

private lemma eChar_one_ne_one {p : ℕ} [Fact p.Prime] : eChar (1 : ZMod p) ≠ 1 := by
  intro h1
  rw [eChar, Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have hp_gt : 1 < p := (Fact.out : p.Prime).one_lt
  have hv1 : (1 : ZMod p).val = 1 := ZMod.val_one p
  rw [hv1] at hk
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2pi : (2 : ℂ) * ↑Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hkp : (k : ℂ) * (p : ℂ) = 1 := by
    have hmul := congrArg (· * (p : ℂ)) hk
    simp only [div_mul_cancel₀ _ hp0, Nat.cast_one] at hmul
    have hk' : 2 * ↑Real.pi * Complex.I * ((k : ℂ) * (p : ℂ)) =
        2 * ↑Real.pi * Complex.I * (1 : ℂ) := by
      linear_combination -hmul
    exact mul_left_cancel₀ h2pi hk'
  have hkpZ : k * (p : ℤ) = 1 := by exact_mod_cast hkp
  have hdvd : (p : ℤ) ∣ 1 := ⟨k, by linarith⟩
  have hdvdN : p ∣ 1 := by simpa using Int.natAbs_dvd_natAbs.mpr hdvd
  have hle : p ≤ 1 := Nat.le_of_dvd (by decide) hdvdN
  omega

private lemma sum_eChar {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    ∑ r : ZMod p, eChar (a * r) = if a = 0 then (p : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [eChar_zero, ZMod.card]
  · rw [if_neg ha]
    have hbij : ∑ r : ZMod p, eChar (a * r) = ∑ u : ZMod p, eChar u :=
      Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ (fun _ => rfl)
    rw [hbij]
    have hshift : eChar (1 : ZMod p) * ∑ u : ZMod p, eChar u = ∑ u : ZMod p, eChar u := by
      rw [Finset.mul_sum]
      simp_rw [← eChar_add]
      exact Fintype.sum_equiv (Equiv.addLeft 1) _ _ (fun _ => rfl)
    have hzero : (eChar (1 : ZMod p) - 1) * ∑ u : ZMod p, eChar u = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr eChar_one_ne_one)

private lemma star_fhat {p : ℕ} [Fact p.Prime] (φ : ZMod p → ℝ) (r : ZMod p) :
    starRingEnd ℂ (fhat φ r) = ∑ x : ZMod p, ((φ x : ℝ) : ℂ) * eChar (-(x * r)) := by
  dsimp only [fhat]
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, Complex.conj_ofReal, star_eChar]

private lemma parseval {p : ℕ} [Fact p.Prime] (φ : ZMod p → ℝ) :
    ∑ r : ZMod p, ‖fhat φ r‖ ^ 2 = (p : ℝ) * ∑ x : ZMod p, (φ x) ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [norm_sq_cast, star_fhat, fhat]
  have h1 : ∀ r : ZMod p,
      (∑ x : ZMod p, ((φ x : ℝ) : ℂ) * eChar (x * r)) *
        (∑ y : ZMod p, ((φ y : ℝ) : ℂ) * eChar (-(y * r))) =
      ∑ x : ZMod p, ∑ y : ZMod p,
        ((φ x : ℝ) : ℂ) * ((φ y : ℝ) : ℂ) * eChar ((x - y) * r) := by
    intro r
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have he : eChar (x * r) * eChar (-(y * r)) = eChar ((x - y) * r) := by
      rw [← eChar_add]; congr 1; ring
    calc ((φ x : ℝ) : ℂ) * eChar (x * r) * (((φ y : ℝ) : ℂ) * eChar (-(y * r)))
        = ((φ x : ℝ) : ℂ) * ((φ y : ℝ) : ℂ) * (eChar (x * r) * eChar (-(y * r))) := by ring
      _ = ((φ x : ℝ) : ℂ) * ((φ y : ℝ) : ℂ) * eChar ((x - y) * r) := by rw [he]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hswap : ∀ x : ZMod p,
      ∑ r : ZMod p, ∑ y : ZMod p, ((φ x : ℝ) : ℂ) * ((φ y : ℝ) : ℂ) * eChar ((x - y) * r) =
      ∑ y : ZMod p, ((φ x : ℝ) : ℂ) * ((φ y : ℝ) : ℂ) * (if x - y = 0 then (p : ℂ) else 0) := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_sum, sum_eChar]
  simp_rw [hswap]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · simp [sq]; ring
  · intro y _ hy
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hy.symm
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ x) h

private lemma cauchy_schwarz_univ {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    (∑ i : ι, a i * b i) ^ 2 ≤ (∑ i : ι, (a i) ^ 2) * (∑ i : ι, (b i) ^ 2) := by
  have hnn : (0 : ℝ) ≤ ∑ i : ι, ∑ j : ι, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i : ι, ∑ j : ι, (a i * b j - a j * b i) ^ 2 =
      2 * ((∑ i : ι, (a i) ^ 2) * (∑ i : ι, (b i) ^ 2) - (∑ i : ι, a i * b i) ^ 2) := by
    have h1 : ∀ i : ι, ∑ j : ι, (a i * b j - a j * b i) ^ 2 =
        (a i) ^ 2 * (∑ j : ι, (b j) ^ 2) - 2 * (a i * b i) * (∑ j : ι, a j * b j) +
          (b i) ^ 2 * (∑ j : ι, (a j) ^ 2) := by
      intro i
      have hsub : ∀ j : ι, (a i * b j - a j * b i) ^ 2 =
          (a i) ^ 2 * (b j) ^ 2 - 2 * (a i * b i) * (a j * b j) + (b i) ^ 2 * (a j) ^ 2 :=
        fun j => by ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

private lemma sq_sum_le_card_mul_sum_sq_univ {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    (∑ i : ι, a i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (a i) ^ 2 := by
  have h := cauchy_schwarz_univ (fun _ : ι => (1 : ℝ)) a
  simpa using h

private lemma mul6_rearr (a b d e g u : ℂ) :
    a * b * (d * e * (g * u)) = b * e * g * (a * d * u) := by ring

private lemma sum_fhat_sq_term {p : ℕ} [Fact p.Prime]
    (c : ZMod p → ℂ) (ξ : ZMod p → ZMod p) (h : ZMod p) :
    (∑ x : ZMod p, c x * c (x + h) * eChar (x * ξ h)) *
      (∑ y : ZMod p, c y * c (y + h) * eChar (-(y * ξ h))) =
    ∑ yk : ZMod p × ZMod p,
      c yk.1 * c (yk.1 + yk.2) *
        (c (yk.1 + h) * c (yk.1 + yk.2 + h) * eChar (yk.2 * ξ h)) := by
  have hinner : ∀ y : ZMod p,
      ∑ x : ZMod p, c x * c (x + h) * eChar (x * ξ h) *
        (c y * c (y + h) * eChar (-(y * ξ h))) =
      ∑ k : ZMod p,
        c y * c (y + k) *
          (c (y + h) * c (y + k + h) * eChar (k * ξ h)) := by
    intro y
    symm
    refine Finset.sum_bij (fun k _ => y + k)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ heq => add_left_cancel heq)
      (fun x _ => ⟨x - y, Finset.mem_univ _, add_sub_cancel y x⟩)
      (fun k _ => ?_)
    have he : eChar ((y + k) * ξ h) * eChar (-(y * ξ h)) = eChar (k * ξ h) := by
      rw [← eChar_add]; congr 1; ring
    rw [← he]
    exact mul6_rearr (c y) (c (y + k)) (c (y + h)) (c (y + k + h))
      (eChar ((y + k) * ξ h)) (eChar (-(y * ξ h)))
  rw [Finset.sum_mul, Fintype.sum_prod_type]
  calc ∑ x : ZMod p, c x * c (x + h) * eChar (x * ξ h) *
          ∑ y : ZMod p, c y * c (y + h) * eChar (-(y * ξ h))
      = ∑ x : ZMod p, ∑ y : ZMod p, c x * c (x + h) * eChar (x * ξ h) *
          (c y * c (y + h) * eChar (-(y * ξ h))) := by
          refine Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
    _ = ∑ y : ZMod p, ∑ x : ZMod p, c x * c (x + h) * eChar (x * ξ h) *
          (c y * c (y + h) * eChar (-(y * ξ h))) := Finset.sum_comm
    _ = ∑ y : ZMod p, ∑ k : ZMod p,
          c y * c (y + k) * (c (y + h) * c (y + k + h) * eChar (k * ξ h)) :=
          Finset.sum_congr rfl fun y _ => hinner y

private lemma sum_fhat_sq_eq_B {p : ℕ} [Fact p.Prime]
    (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) (U : Finset (ZMod p)) :
    ((∑ h ∈ U, ‖fhat (fun x => f x * f (x + h)) (ξ h)‖ ^ 2 : ℝ) : ℂ) =
      ∑ yk : ZMod p × ZMod p,
        ((f yk.1 * f (yk.1 + yk.2) : ℝ) : ℂ) *
          (∑ h ∈ U, ((f (yk.1 + h) * f (yk.1 + yk.2 + h) : ℝ) : ℂ) * eChar (yk.2 * ξ h)) := by
  push_cast
  simp_rw [norm_sq_cast, star_fhat, fhat, Complex.ofReal_mul]
  simp_rw [sum_fhat_sq_term (fun x => (f x : ℂ)) ξ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun yk _ => ?_
  rw [← Finset.mul_sum]

private lemma sum_B_norm_sq_eq {p : ℕ} [Fact p.Prime]
    (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) (U : Finset (ZMod p)) :
    ∑ yk : ZMod p × ZMod p,
        ‖∑ h ∈ U, ((f (yk.1 + h) * f (yk.1 + yk.2 + h) : ℝ) : ℂ) * eChar (yk.2 * ξ h)‖ ^ 2 =
      ∑ hh ∈ U ×ˢ U,
        ‖fhat (fun x => f x * f (x + (hh.2 - hh.1))) (ξ hh.1 - ξ hh.2)‖ ^ 2 := by
  let B : ZMod p × ZMod p → ℂ := fun yk =>
    ∑ h ∈ U, ((f (yk.1 + h) * f (yk.1 + yk.2 + h) : ℝ) : ℂ) * eChar (yk.2 * ξ h)
  change ∑ yk : ZMod p × ZMod p, ‖B yk‖ ^ 2 = _
  apply Complex.ofReal_injective
  push_cast
  simp_rw [norm_sq_cast]
  have hstarB : ∀ yk : ZMod p × ZMod p, starRingEnd ℂ (B yk) =
      ∑ h₂ ∈ U, ((f (yk.1 + h₂) * f (yk.1 + yk.2 + h₂) : ℝ) : ℂ) * eChar (-(yk.2 * ξ h₂)) := by
    intro yk
    dsimp only [B]
    rw [map_sum]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [map_mul, Complex.conj_ofReal, star_eChar]
  have hexpB : ∀ yk : ZMod p × ZMod p, B yk * starRingEnd ℂ (B yk) =
      ∑ hh ∈ U ×ˢ U,
        ((f (yk.1 + hh.1) * f (yk.1 + yk.2 + hh.1) *
          f (yk.1 + hh.2) * f (yk.1 + yk.2 + hh.2) : ℝ) : ℂ) *
          eChar (yk.2 * (ξ hh.1 - ξ hh.2)) := by
    intro yk
    rw [hstarB yk]
    dsimp only [B]
    rw [Finset.sum_mul, Finset.sum_product]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    have he : eChar (yk.2 * ξ h₁) * eChar (-(yk.2 * ξ h₂)) = eChar (yk.2 * (ξ h₁ - ξ h₂)) := by
      rw [← eChar_add]; congr 1; ring
    push_cast
    calc (f (yk.1 + h₁) : ℂ) * (f (yk.1 + yk.2 + h₁) : ℂ) * eChar (yk.2 * ξ h₁) *
          ((f (yk.1 + h₂) : ℂ) * (f (yk.1 + yk.2 + h₂) : ℂ) * eChar (-(yk.2 * ξ h₂)))
        = (f (yk.1 + h₁) : ℂ) * (f (yk.1 + yk.2 + h₁) : ℂ) *
            (f (yk.1 + h₂) : ℂ) * (f (yk.1 + yk.2 + h₂) : ℂ) *
            (eChar (yk.2 * ξ h₁) * eChar (-(yk.2 * ξ h₂))) := by ring
      _ = _ := by rw [he]
  simp_rw [hexpB]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun hh _ => ?_
  rw [Fintype.sum_prod_type]
  have hre1 : ∑ y : ZMod p, ∑ k : ZMod p,
        ((f (y + hh.1) * f (y + k + hh.1) * f (y + hh.2) * f (y + k + hh.2) : ℝ) : ℂ) *
          eChar (k * (ξ hh.1 - ξ hh.2)) =
      ∑ u : ZMod p, ∑ v : ZMod p,
        ((f v * f (v + (hh.2 - hh.1)) : ℝ) : ℂ) * eChar (v * (ξ hh.1 - ξ hh.2)) *
          (((f u * f (u + (hh.2 - hh.1)) : ℝ) : ℂ) * eChar (-(u * (ξ hh.1 - ξ hh.2)))) := by
    refine Fintype.sum_equiv (Equiv.addRight hh.1) _ _ fun y => ?_
    refine Fintype.sum_equiv (Equiv.addLeft (y + hh.1)) _ _ fun k => ?_
    change ((f (y + hh.1) * f (y + k + hh.1) * f (y + hh.2) * f (y + k + hh.2) : ℝ) : ℂ) *
        eChar (k * (ξ hh.1 - ξ hh.2)) =
      ((f (y + hh.1 + k) * f (y + hh.1 + k + (hh.2 - hh.1)) : ℝ) : ℂ) *
          eChar ((y + hh.1 + k) * (ξ hh.1 - ξ hh.2)) *
        (((f (y + hh.1) * f (y + hh.1 + (hh.2 - hh.1)) : ℝ) : ℂ) *
          eChar (-((y + hh.1) * (ξ hh.1 - ξ hh.2))))
    have hu2 : y + hh.1 + (hh.2 - hh.1) = y + hh.2 := by ring
    have hv1 : y + hh.1 + k = y + k + hh.1 := by ring
    have hv2 : y + hh.1 + k + (hh.2 - hh.1) = y + k + hh.2 := by ring
    have he : eChar ((y + hh.1 + k) * (ξ hh.1 - ξ hh.2)) * eChar (-((y + hh.1) * (ξ hh.1 - ξ hh.2))) =
        eChar (k * (ξ hh.1 - ξ hh.2)) := by
      rw [← eChar_add]; congr 1; ring
    rw [hu2, hv2, hv1]
    push_cast
    calc (f (y + hh.1) : ℂ) * (f (y + k + hh.1) : ℂ) * (f (y + hh.2) : ℂ) * (f (y + k + hh.2) : ℂ) *
          eChar (k * (ξ hh.1 - ξ hh.2))
        = (f (y + hh.1) : ℂ) * (f (y + k + hh.1) : ℂ) * (f (y + hh.2) : ℂ) * (f (y + k + hh.2) : ℂ) *
            (eChar ((y + hh.1 + k) * (ξ hh.1 - ξ hh.2)) * eChar (-((y + hh.1) * (ξ hh.1 - ξ hh.2)))) := by
          rw [he]
      _ = _ := by rw [hv1]; ring
  rw [hre1, Finset.sum_comm]
  rw [star_fhat, fhat, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm

private lemma sum_fiber_sq_eq_energy {p : ℕ} [Fact p.Prime]
    (ξ : ZMod p → ZMod p) (U : Finset (ZMod p)) :
    ∑ dr : ZMod p × ZMod p,
        ((((U ×ˢ U).filter (fun hh => (hh.2 - hh.1, ξ hh.1 - ξ hh.2) = dr)).card : ℕ) : ℝ) ^ 2 =
      ((((U ×ˢ U) ×ˢ (U ×ˢ U)).filter (fun t =>
        t.1.1 + t.1.2 = t.2.1 + t.2.2 ∧ ξ t.1.1 + ξ t.1.2 = ξ t.2.1 + ξ t.2.2)).card : ℝ) := by
  let ψ : ZMod p × ZMod p → ZMod p × ZMod p := fun hh => (hh.2 - hh.1, ξ hh.1 - ξ hh.2)
  let N : ZMod p × ZMod p → ℕ := fun dr => ((U ×ˢ U).filter (fun hh => ψ hh = dr)).card
  let EnergySet := ((U ×ˢ U) ×ˢ (U ×ˢ U)).filter (fun t =>
    t.1.1 + t.1.2 = t.2.1 + t.2.2 ∧ ξ t.1.1 + ξ t.1.2 = ξ t.2.1 + ξ t.2.2)
  have hnat : ∑ dr : ZMod p × ZMod p, (N dr) ^ 2 = EnergySet.card := by
    let DiffSet := ((U ×ˢ U) ×ˢ (U ×ˢ U)).filter (fun t => ψ t.1 = ψ t.2)
    have h1 : ∑ dr : ZMod p × ZMod p, (N dr) ^ 2 = DiffSet.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun t => ψ t.1) (s := DiffSet) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun dr _ => ?_
      have hEq : DiffSet.filter (fun t => ψ t.1 = dr) =
          ((U ×ˢ U).filter (fun hh => ψ hh = dr)) ×ˢ ((U ×ˢ U).filter (fun hh => ψ hh = dr)) := by
        ext ⟨a, b⟩
        simp only [DiffSet, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨⟨⟨ha, hb⟩, hab⟩, hdr⟩
          exact ⟨⟨ha, hdr⟩, ⟨hb, hab.symm.trans hdr⟩⟩
        · rintro ⟨⟨ha, hadr⟩, ⟨hb, hbdr⟩⟩
          exact ⟨⟨⟨ha, hb⟩, hadr.trans hbdr.symm⟩, hadr⟩
      rw [hEq, Finset.card_product, sq]
    have h2 : DiffSet.card = EnergySet.card := by
      refine Finset.card_bij (fun t _ => ((t.1.1, t.2.2), (t.2.1, t.1.2))) ?_ ?_ ?_
      · intro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ht
        simp only [DiffSet, EnergySet, ψ, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq] at ht ⊢
        rcases ht with ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, hsub1, hsub2⟩
        refine ⟨⟨⟨ha, hd⟩, ⟨hc, hb⟩⟩, ?_, ?_⟩
        · linear_combination -hsub1
        · linear_combination hsub2
      · intro ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩ _ ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        rfl
      · intro ⟨⟨a, d⟩, ⟨c, b⟩⟩ ht
        refine ⟨((a, b), (c, d)), ?_, rfl⟩
        simp only [DiffSet, EnergySet, ψ, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq] at ht ⊢
        rcases ht with ⟨⟨⟨ha, hd⟩, ⟨hc, hb⟩⟩, hadd1, hadd2⟩
        refine ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, ?_, ?_⟩
        · linear_combination -hadd1
        · linear_combination hadd2
    exact h1.trans h2
  exact_mod_cast hnat

private lemma sum_fhat_fourth_le {p : ℕ} [Fact p.Prime]
    (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∑ dr : ZMod p × ZMod p, (‖fhat (fun x => f x * f (x + dr.1)) dr.2‖ ^ 2) ^ 2 ≤ (p : ℝ) ^ 5 := by
  let g1 : ZMod p → ZMod p → ℝ := fun h x => f x * f (x + h)
  have hg1_bd : ∀ h x : ZMod p, |g1 h x| ≤ 1 := by
    intro h x; dsimp only [g1]; rw [abs_mul]
    nlinarith [hf x, hf (x + h), abs_nonneg (f x), abs_nonneg (f (x + h))]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [Fintype.sum_prod_type]
  have hper_d : ∀ d : ZMod p, ∑ r : ZMod p, (‖fhat (g1 d) r‖ ^ 2) ^ 2 ≤ (p : ℝ) ^ 4 := by
    intro d
    have hmax : ∀ r : ZMod p, ‖fhat (g1 d) r‖ ^ 2 ≤ (p : ℝ) ^ 2 := by
      intro r
      dsimp only [fhat]
      have hnorm : ‖∑ x : ZMod p, ((g1 d x : ℝ) : ℂ) * eChar (x * r)‖ ≤ (p : ℝ) := by
        calc ‖∑ x : ZMod p, ((g1 d x : ℝ) : ℂ) * eChar (x * r)‖
            ≤ ∑ x : ZMod p, ‖((g1 d x : ℝ) : ℂ) * eChar (x * r)‖ := norm_sum_le _ _
          _ ≤ ∑ _x : ZMod p, (1 : ℝ) := by
              refine Finset.sum_le_sum fun x _ => ?_
              rw [norm_mul, norm_eChar, mul_one, Complex.norm_real, Real.norm_eq_abs]
              exact hg1_bd d x
          _ = (p : ℝ) := by simp [ZMod.card]
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hpar : ∑ r : ZMod p, ‖fhat (g1 d) r‖ ^ 2 ≤ (p : ℝ) ^ 2 := by
      rw [parseval (g1 d)]
      have hsq : ∑ x : ZMod p, (g1 d x) ^ 2 ≤ (p : ℝ) := by
        calc ∑ x : ZMod p, (g1 d x) ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) := by
              refine Finset.sum_le_sum fun x _ => ?_
              have h1 : |g1 d x| ^ 2 ≤ 1 ^ 2 := by nlinarith [hg1_bd d x, abs_nonneg (g1 d x)]
              simpa [sq_abs] using h1
          _ = (p : ℝ) := by simp [ZMod.card]
      nlinarith
    calc ∑ r : ZMod p, (‖fhat (g1 d) r‖ ^ 2) ^ 2
        = ∑ r : ZMod p, ‖fhat (g1 d) r‖ ^ 2 * ‖fhat (g1 d) r‖ ^ 2 := Finset.sum_congr rfl fun _ _ => sq _
      _ ≤ ∑ r : ZMod p, (p : ℝ) ^ 2 * ‖fhat (g1 d) r‖ ^ 2 :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hmax r) (sq_nonneg _)
      _ = (p : ℝ) ^ 2 * ∑ r : ZMod p, ‖fhat (g1 d) r‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (p : ℝ) ^ 2 * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hpar (sq_nonneg _)
      _ = (p : ℝ) ^ 4 := by ring
  calc ∑ d : ZMod p, ∑ r : ZMod p, (‖fhat (g1 d) r‖ ^ 2) ^ 2
      ≤ ∑ _d : ZMod p, (p : ℝ) ^ 4 := Finset.sum_le_sum fun d _ => hper_d d
    _ = (p : ℝ) ^ 5 := by simp [ZMod.card]; ring

theorem solution_aux :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R3.H3 := by
  intro p hp f hf
  dsimp only
  intro ξ η hη hsum_lb
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let g1 : ZMod p → ZMod p → ℝ := fun h x => f x * f (x + h)
  have hg1_bd : ∀ h x : ZMod p, |g1 h x| ≤ 1 := by
    intro h x
    dsimp only [g1]
    rw [abs_mul]
    nlinarith [hf x, hf (x + h), abs_nonneg (f x), abs_nonneg (f (x + h))]
  let U : Finset (ZMod p) :=
    Finset.univ.filter (fun h : ZMod p => (η / 2) * (p : ℝ) ^ 2 ≤ ‖fhat (g1 h) (ξ h)‖ ^ 2)
  refine ⟨U, fun h hh => (Finset.mem_filter.mp hh).2, ?_⟩
  let S : ℝ := ∑ h ∈ U, ‖fhat (g1 h) (ξ h)‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS_lb : (η / 2) * (p : ℝ) ^ 3 ≤ S := by
    let Uc := Finset.univ.filter (fun h : ZMod p => ¬ (η / 2) * (p : ℝ) ^ 2 ≤ ‖fhat (g1 h) (ξ h)‖ ^ 2)
    have hsplit : ∑ h : ZMod p, ‖fhat (g1 h) (ξ h)‖ ^ 2 = S + ∑ h ∈ Uc, ‖fhat (g1 h) (ξ h)‖ ^ 2 :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun h : ZMod p => (η / 2) * (p : ℝ) ^ 2 ≤ ‖fhat (g1 h) (ξ h)‖ ^ 2)
        (fun h : ZMod p => ‖fhat (g1 h) (ξ h)‖ ^ 2)).symm
    have hUc_ub : ∑ h ∈ Uc, ‖fhat (g1 h) (ξ h)‖ ^ 2 ≤ (η / 2) * (p : ℝ) ^ 3 := by
      have hcard : (Uc.card : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Finset.card_le_univ Uc).trans_eq (ZMod.card p)
      calc ∑ h ∈ Uc, ‖fhat (g1 h) (ξ h)‖ ^ 2
          ≤ ∑ _h ∈ Uc, ((η / 2) * (p : ℝ) ^ 2) :=
            Finset.sum_le_sum fun h hh => le_of_not_ge (Finset.mem_filter.mp hh).2
        _ = (Uc.card : ℝ) * ((η / 2) * (p : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (p : ℝ) * ((η / 2) * (p : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (η / 2) * (p : ℝ) ^ 3 := by ring
    have hsum_lb' : η * (p : ℝ) ^ 3 ≤ ∑ h₁ : ZMod p, ‖fhat (g1 h₁) (ξ h₁)‖ ^ 2 := hsum_lb
    linarith
  let B : ZMod p × ZMod p → ℂ := fun yk =>
    ∑ h ∈ U, ((f (yk.1 + h) * f (yk.1 + yk.2 + h) : ℝ) : ℂ) * eChar (yk.2 * ξ h)
  have hS_norm_le : S ≤ ∑ yk : ZMod p × ZMod p, ‖B yk‖ := by
    have hnorm : ‖(S : ℂ)‖ = S := by rw [Complex.norm_real, Real.norm_of_nonneg hS_nn]
    rw [← hnorm, sum_fhat_sq_eq_B f ξ U]
    calc ‖∑ yk : ZMod p × ZMod p, ((f yk.1 * f (yk.1 + yk.2) : ℝ) : ℂ) * B yk‖
        ≤ ∑ yk : ZMod p × ZMod p, ‖((f yk.1 * f (yk.1 + yk.2) : ℝ) : ℂ) * B yk‖ := norm_sum_le _ _
      _ ≤ ∑ yk : ZMod p × ZMod p, ‖B yk‖ := by
          refine Finset.sum_le_sum fun yk _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have h1 : |f yk.1 * f (yk.1 + yk.2)| ≤ 1 := hg1_bd yk.2 yk.1
          nlinarith [norm_nonneg (B yk)]
  have hCS1 : S ^ 2 ≤ (p : ℝ) ^ 2 * ∑ yk : ZMod p × ZMod p, ‖B yk‖ ^ 2 := by
    have hcard : (Fintype.card (ZMod p × ZMod p) : ℝ) = (p : ℝ) ^ 2 := by
      simp [Fintype.card_prod, ZMod.card, sq]
    calc S ^ 2 ≤ (∑ yk : ZMod p × ZMod p, ‖B yk‖) ^ 2 := pow_le_pow_left₀ hS_nn hS_norm_le 2
      _ ≤ (Fintype.card (ZMod p × ZMod p) : ℝ) * ∑ yk : ZMod p × ZMod p, ‖B yk‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq_univ (fun yk => ‖B yk‖)
      _ = (p : ℝ) ^ 2 * ∑ yk : ZMod p × ZMod p, ‖B yk‖ ^ 2 := by rw [hcard]
  let Φ : ZMod p × ZMod p → ℝ := fun dr => ‖fhat (g1 dr.1) dr.2‖ ^ 2
  let ψ : ZMod p × ZMod p → ZMod p × ZMod p := fun hh => (hh.2 - hh.1, ξ hh.1 - ξ hh.2)
  let N : ZMod p × ZMod p → ℕ := fun dr => ((U ×ˢ U).filter (fun hh => ψ hh = dr)).card
  have hfib : ∑ hh ∈ U ×ˢ U, Φ (ψ hh) = ∑ dr : ZMod p × ZMod p, (N dr : ℝ) * Φ dr := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := U ×ˢ U) (t := Finset.univ) (g := ψ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun dr _ => ?_
    have hcongr : ∑ hh ∈ (U ×ˢ U).filter (fun hh => ψ hh = dr), Φ (ψ hh) =
        ∑ _hh ∈ (U ×ˢ U).filter (fun hh => ψ hh = dr), Φ dr :=
      Finset.sum_congr rfl fun hh hhh => by rw [(Finset.mem_filter.mp hhh).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  let EnergySet := ((U ×ˢ U) ×ˢ (U ×ˢ U)).filter (fun t =>
    t.1.1 + t.1.2 = t.2.1 + t.2.2 ∧ ξ t.1.1 + ξ t.1.2 = ξ t.2.1 + ξ t.2.2)
  have hS4_ub : S ^ 4 ≤ (p : ℝ) ^ 9 * (EnergySet.card : ℝ) := by
    have hCS1' : S ^ 2 ≤ (p : ℝ) ^ 2 * ∑ dr : ZMod p × ZMod p, (N dr : ℝ) * Φ dr := by
      rwa [sum_B_norm_sq_eq f ξ U, hfib] at hCS1
    have hCS2 := cauchy_schwarz_univ (fun dr => (N dr : ℝ)) Φ
    have hN_sq_eq : ∑ dr : ZMod p × ZMod p, (N dr : ℝ) ^ 2 = (EnergySet.card : ℝ) :=
      sum_fiber_sq_eq_energy ξ U
    have hPhi_sq_ub : ∑ dr : ZMod p × ZMod p, (Φ dr) ^ 2 ≤ (p : ℝ) ^ 5 :=
      sum_fhat_fourth_le f hf
    calc S ^ 4 = (S ^ 2) ^ 2 := by ring
      _ ≤ ((p : ℝ) ^ 2 * ∑ dr : ZMod p × ZMod p, (N dr : ℝ) * Φ dr) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg S) hCS1' 2
      _ = (p : ℝ) ^ 4 * (∑ dr : ZMod p × ZMod p, (N dr : ℝ) * Φ dr) ^ 2 := by ring
      _ ≤ (p : ℝ) ^ 4 * ((∑ dr : ZMod p × ZMod p, (N dr : ℝ) ^ 2) *
            (∑ dr : ZMod p × ZMod p, (Φ dr) ^ 2)) :=
          mul_le_mul_of_nonneg_left hCS2 (by positivity)
      _ = (p : ℝ) ^ 4 * ((EnergySet.card : ℝ) * ∑ dr : ZMod p × ZMod p, (Φ dr) ^ 2) := by
          rw [hN_sq_eq]
      _ ≤ (p : ℝ) ^ 4 * ((EnergySet.card : ℝ) * (p : ℝ) ^ 5) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hPhi_sq_ub (Nat.cast_nonneg _)) (by positivity)
      _ = (p : ℝ) ^ 9 * (EnergySet.card : ℝ) := by ring
  have hS4_lb : (p : ℝ) ^ 9 * ((η ^ 4 / 16) * (p : ℝ) ^ 3) ≤ S ^ 4 := by
    calc (p : ℝ) ^ 9 * ((η ^ 4 / 16) * (p : ℝ) ^ 3)
        = ((η / 2) * (p : ℝ) ^ 3) ^ 4 := by ring
      _ ≤ S ^ 4 := pow_le_pow_left₀ (by positivity) hS_lb 4
  exact le_of_mul_le_mul_left (hS4_lb.trans hS4_ub) (pow_pos hp_pos 9)

end OMA.Proof_Erdos142_Up95052_H3

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R3.H3 :=
  OMA.Proof_Erdos142_Up95052_H3.solution_aux
