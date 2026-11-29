import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R3
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R3.H2.R2.H1.R3.H2

Gowers U^3 Parseval derivative-spectrum extraction on `ZMod p`:
For each shift `h₁ : ZMod p`, let `φ := g1 h₁` (so `|φ x| ≤ 1`).
1. By character orthogonality on `ZMod p`, Parseval gives `∑ r, ‖φ̂ r‖ ^ 2 = p * ∑ x, (φ x) ^ 2 ≤ p ^ 2`,
   and the fourth moment identity gives
   `∑ r, ‖φ̂ r‖ ^ 4 = p * ∑ h₂, ∑ h₃, ∑ x, φ x * φ (x + h₂) * φ (x + h₃) * φ (x + h₃ + h₂)`.
2. Choosing `ξ h₁` maximizing `‖φ̂ r‖ ^ 2` over `r : ZMod p`, we pull out `‖φ̂ (ξ h₁)‖ ^ 2` and apply
   Parseval to obtain `∑ h₂, ∑ h₃, ∑ x, g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃) ≤ p * ‖φ̂ (ξ h₁)‖ ^ 2`.
3. Summing over `h₁ : ZMod p` concludes.
-/

namespace OMA.Proof_Erdos142_Up95052_H2

open Finset
open scoped BigOperators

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

private lemma norm_sq_cast {z : ℂ} : ((‖z‖ : ℂ) ^ 2) = z * starRingEnd ℂ z := by
  rw [← Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]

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
      rw [← eChar_add]
      congr 1
      ring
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
  · simp [sq]
    ring
  · intro y _ hy
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hy.symm
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ x) h

private lemma fourth_moment {p : ℕ} [Fact p.Prime] (φ : ZMod p → ℝ) :
    ∑ r : ZMod p, ‖fhat φ r‖ ^ 4 =
      (p : ℝ) * ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ x : ZMod p,
        (φ x * φ (x + h₂)) * (φ (x + h₃) * φ (x + h₃ + h₂)) := by
  apply Complex.ofReal_injective
  push_cast
  have hpow4 : ∀ r : ZMod p, ((‖fhat φ r‖ : ℂ) ^ 4) =
      (fhat φ r * starRingEnd ℂ (fhat φ r)) * (fhat φ r * starRingEnd ℂ (fhat φ r)) := by
    intro r
    calc ((‖fhat φ r‖ : ℂ) ^ 4) = ((‖fhat φ r‖ : ℂ) ^ 2) * ((‖fhat φ r‖ : ℂ) ^ 2) := by ring
      _ = _ := by rw [norm_sq_cast]
  simp_rw [hpow4, star_fhat, fhat]
  have hexp : ∀ r : ZMod p,
      ((∑ a : ZMod p, ((φ a : ℝ) : ℂ) * eChar (a * r)) *
        (∑ b : ZMod p, ((φ b : ℝ) : ℂ) * eChar (-(b * r)))) *
      ((∑ c : ZMod p, ((φ c : ℝ) : ℂ) * eChar (c * r)) *
        (∑ d : ZMod p, ((φ d : ℝ) : ℂ) * eChar (-(d * r)))) =
      ∑ a : ZMod p, ∑ b : ZMod p, ∑ d : ZMod p, ∑ c : ZMod p,
        ((φ a : ℝ) : ℂ) * ((φ b : ℝ) : ℂ) * ((φ d : ℝ) : ℂ) * ((φ c : ℝ) : ℂ) *
          eChar ((a + c - b - d) * r) := by
    intro r
    have hpair1 : (∑ a : ZMod p, ((φ a : ℝ) : ℂ) * eChar (a * r)) *
        (∑ b : ZMod p, ((φ b : ℝ) : ℂ) * eChar (-(b * r))) =
        ∑ a : ZMod p, ∑ b : ZMod p, (((φ a : ℝ) : ℂ) * eChar (a * r)) * (((φ b : ℝ) : ℂ) * eChar (-(b * r))) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    have hpair2 : (∑ c : ZMod p, ((φ c : ℝ) : ℂ) * eChar (c * r)) *
        (∑ d : ZMod p, ((φ d : ℝ) : ℂ) * eChar (-(d * r))) =
        ∑ d : ZMod p, ∑ c : ZMod p, (((φ c : ℝ) : ℂ) * eChar (c * r)) * (((φ d : ℝ) : ℂ) * eChar (-(d * r))) := by
      rw [Finset.sum_mul, Finset.sum_comm]
      rw [Finset.sum_comm]
      calc ∑ c : ZMod p, ((φ c : ℝ) : ℂ) * eChar (c * r) * ∑ d : ZMod p, ((φ d : ℝ) : ℂ) * eChar (-(d * r))
          = ∑ c : ZMod p, ∑ d : ZMod p, (((φ c : ℝ) : ℂ) * eChar (c * r)) * (((φ d : ℝ) : ℂ) * eChar (-(d * r))) :=
            Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
        _ = _ := Finset.sum_comm
    have hmul_eq := congrArg₂ (· * ·) hpair1 hpair2
    rw [hmul_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have he : eChar (a * r) * eChar (-(b * r)) * (eChar (c * r) * eChar (-(d * r))) =
        eChar ((a + c - b - d) * r) := by
      rw [← eChar_add, ← eChar_add, ← eChar_add]
      congr 1
      ring
    calc ((φ a : ℝ) : ℂ) * eChar (a * r) * (((φ b : ℝ) : ℂ) * eChar (-(b * r))) *
          (((φ c : ℝ) : ℂ) * eChar (c * r) * (((φ d : ℝ) : ℂ) * eChar (-(d * r))))
        = ((φ a : ℝ) : ℂ) * ((φ b : ℝ) : ℂ) * ((φ d : ℝ) : ℂ) * ((φ c : ℝ) : ℂ) *
            (eChar (a * r) * eChar (-(b * r)) * (eChar (c * r) * eChar (-(d * r)))) := by ring
      _ = _ := by rw [he]
  simp_rw [hexp]
  -- Move ∑ r inside all four sums
  have hmove : ∑ r : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p, ∑ d : ZMod p, ∑ c : ZMod p,
        ((φ a : ℝ) : ℂ) * ((φ b : ℝ) : ℂ) * ((φ d : ℝ) : ℂ) * ((φ c : ℝ) : ℂ) *
          eChar ((a + c - b - d) * r) =
      ∑ a : ZMod p, ∑ b : ZMod p, ∑ d : ZMod p, ∑ c : ZMod p,
        ((φ a : ℝ) : ℂ) * ((φ b : ℝ) : ℂ) * ((φ d : ℝ) : ℂ) * ((φ c : ℝ) : ℂ) *
          (∑ r : ZMod p, eChar ((a + c - b - d) * r)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.mul_sum]
  rw [hmove]
  simp_rw [sum_eChar]
  have hcoll : ∀ a b d : ZMod p,
      ∑ c : ZMod p,
        ((φ a : ℝ) : ℂ) * ((φ b : ℝ) : ℂ) * ((φ d : ℝ) : ℂ) * ((φ c : ℝ) : ℂ) *
          (if a + c - b - d = 0 then (p : ℂ) else 0) =
      (p : ℂ) * (((φ a : ℝ) : ℂ) * ((φ b : ℝ) : ℂ) *
        (((φ d : ℝ) : ℂ) * ((φ (b + d - a) : ℝ) : ℂ))) := by
    intro a b d
    rw [Finset.sum_eq_single (b + d - a)]
    · have hz : a + (b + d - a) - b - d = 0 := by ring
      rw [if_pos hz]
      ring
    · intro c _ hc
      have hne : a + c - b - d ≠ 0 := by
        intro h0
        apply hc
        linear_combination h0
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hcoll, ← Finset.mul_sum]
  congr 1
  -- Reindex b = a + h₂, d = a + h₃, then reorder sums
  have hre : ∀ a : ZMod p,
      ∑ b : ZMod p, ((φ a : ℝ) : ℂ) * ((φ b : ℝ) : ℂ) *
          ∑ d : ZMod p, ((φ d : ℝ) : ℂ) * ((φ (b + d - a) : ℝ) : ℂ) =
      ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        ((φ a : ℝ) : ℂ) * ((φ (a + h₂) : ℝ) : ℂ) *
          (((φ (a + h₃) : ℝ) : ℂ) * ((φ (a + h₃ + h₂) : ℝ) : ℂ)) := by
    intro a
    simp_rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.addLeft a) _ _ fun h₂ => ?_).symm
    refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun h₃ => ?_
    have heq : a + h₂ + (a + h₃) - a = a + h₃ + h₂ := by ring
    change ((φ a : ℝ) : ℂ) * ((φ (a + h₂) : ℝ) : ℂ) *
        (((φ (a + h₃) : ℝ) : ℂ) * ((φ (a + h₃ + h₂) : ℝ) : ℂ)) =
      ((φ a : ℝ) : ℂ) * ((φ (a + h₂) : ℝ) : ℂ) *
        (((φ (a + h₃) : ℝ) : ℂ) * ((φ (a + h₂ + (a + h₃) - a) : ℝ) : ℂ))
    rw [heq]
  trans (∑ a : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
    ((φ a : ℝ) : ℂ) * ((φ (a + h₂) : ℝ) : ℂ) *
      (((φ (a + h₃) : ℝ) : ℂ) * ((φ (a + h₃ + h₂) : ℝ) : ℂ)))
  · exact Finset.sum_congr rfl fun a _ => hre a
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₂ _ => Finset.sum_comm

theorem solution_aux :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R3.H2 := by
  intro p hp f hf
  dsimp only
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hex : ∀ h₁ : ZMod p, ∃ r₀ : ZMod p,
      ∀ r : ZMod p, ‖fhat (fun x => f x * f (x + h₁)) r‖ ^ 2 ≤
        ‖fhat (fun x => f x * f (x + h₁)) r₀‖ ^ 2 := by
    intro h₁
    obtain ⟨r₀, _, hr₀⟩ := Finset.exists_max_image Finset.univ
      (fun r : ZMod p => ‖fhat (fun x => f x * f (x + h₁)) r‖ ^ 2) ⟨0, Finset.mem_univ 0⟩
    exact ⟨r₀, fun r => hr₀ r (Finset.mem_univ r)⟩
  choose ξ hξ using hex
  refine ⟨ξ, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h₁ _ => ?_
  let φ : ZMod p → ℝ := fun x => f x * f (x + h₁)
  have hφ_bd : ∀ x : ZMod p, (φ x) ^ 2 ≤ 1 := by
    intro x
    have h1 : |φ x| ≤ 1 := by
      dsimp only [φ]
      rw [abs_mul]
      nlinarith [hf x, hf (x + h₁), abs_nonneg (f x), abs_nonneg (f (x + h₁))]
    have h2 : |φ x| ^ 2 ≤ 1 ^ 2 := by nlinarith [abs_nonneg (φ x)]
    simpa [sq_abs] using h2
  have hparseval : ∑ r : ZMod p, ‖fhat φ r‖ ^ 2 ≤ (p : ℝ) ^ 2 := by
    rw [parseval φ]
    have hsum : ∑ x : ZMod p, (φ x) ^ 2 ≤ (p : ℝ) := by
      calc ∑ x : ZMod p, (φ x) ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) :=
            Finset.sum_le_sum fun x _ => hφ_bd x
        _ = (p : ℝ) := by simp [ZMod.card]
    nlinarith
  have h4 := fourth_moment φ
  have hle4 : (p : ℝ) * ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ x : ZMod p,
        (φ x * φ (x + h₂)) * (φ (x + h₃) * φ (x + h₃ + h₂)) ≤
      (p : ℝ) * ((p : ℝ) * ‖fhat φ (ξ h₁)‖ ^ 2) := by
    rw [← h4]
    calc ∑ r : ZMod p, ‖fhat φ r‖ ^ 4
        = ∑ r : ZMod p, ‖fhat φ r‖ ^ 2 * ‖fhat φ r‖ ^ 2 := by
            refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ ∑ r : ZMod p, ‖fhat φ (ξ h₁)‖ ^ 2 * ‖fhat φ r‖ ^ 2 :=
            Finset.sum_le_sum fun r _ =>
              mul_le_mul_of_nonneg_right (hξ h₁ r) (sq_nonneg _)
      _ = ‖fhat φ (ξ h₁)‖ ^ 2 * ∑ r : ZMod p, ‖fhat φ r‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖fhat φ (ξ h₁)‖ ^ 2 * (p : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hparseval (sq_nonneg _)
      _ = (p : ℝ) * ((p : ℝ) * ‖fhat φ (ξ h₁)‖ ^ 2) := by ring
  simpa only [φ, fhat, eChar] using le_of_mul_le_mul_left hle4 hp_pos

end OMA.Proof_Erdos142_Up95052_H2

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R3.H2 :=
  OMA.Proof_Erdos142_Up95052_H2.solution_aux
