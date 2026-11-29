import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H1_R2_H2_R1_H2_R1_H4_R1

/-!
# Proof of Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R3.H1.R2.H2.R1.H2.R1.H4.R1.H1

For prime `p` and `ξ : ZMod p → ZMod p`, let `S(r, s) = ∑ h : ZMod p, e((r*h + s*ξ h)/p)`.
By orthogonality of additive characters on `ZMod p`:
1. `∑ r, ∑ s, ‖S(r, s)‖^4 = p^2 * E(ξ)`.
2. `∑ r, ∑ s, ‖S(r, s)‖^2 = p^3`.
3. For `s = 0`, `S(r, 0) = p` if `r = 0` and `0` otherwise, contributing `p^4` to the fourth moment.
Hence `p^2 * E(ξ) - p^4 = ∑_{s ≠ 0, r} ‖S(r, s)‖^4 ≤ (max_{s ≠ 0} ‖S(r, s)‖^2) * p^3`,
and dividing by `p^2 > 0` yields `(r₀, s₀)` with `s₀ ≠ 0` and `E(ξ) - p^2 ≤ p * ‖S(r₀, s₀)‖^2`.
-/

namespace OMA.Proof_Erdos142_Up80392_H1

open Finset Complex
open scoped BigOperators

private noncomputable def eZ (p : ℕ) (x : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℕ) : ℂ) / (p : ℂ))

private lemma eZ_zero (p : ℕ) : eZ p 0 = 1 := by
  simp [eZ]

private lemma eZ_add {p : ℕ} [Fact p.Prime] (x y : ZMod p) :
    eZ p (x + y) = eZ p x * eZ p y := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  unfold eZ
  rw [← Complex.exp_add]
  have hval : ((x + y).val : ℕ) = (x.val + y.val) % p := ZMod.val_add x y
  have hdiv : x.val + y.val = p * ((x.val + y.val) / p) + (x.val + y.val) % p :=
    (Nat.div_add_mod (x.val + y.val) p).symm
  set q := (x.val + y.val) / p
  have hcast : (((x + y).val : ℕ) : ℂ) = (x.val : ℂ) + (y.val : ℂ) - (p : ℂ) * (q : ℂ) := by
    have h1 : ((x.val + y.val : ℕ) : ℂ) = (p : ℂ) * (q : ℂ) + (((x + y).val : ℕ) : ℂ) := by
      rw [hval]
      exact_mod_cast hdiv
    push_cast at h1
    linear_combination -h1
  have hexp :
      2 * Real.pi * Complex.I * (((x + y).val : ℕ) : ℂ) / (p : ℂ) =
      (2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ) +
        2 * Real.pi * Complex.I * (y.val : ℂ) / (p : ℂ)) -
      (q : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hcast]
    field_simp [hp0]
  rw [hexp, Complex.exp_sub, Complex.exp_nat_mul_two_pi_mul_I, div_one]

private lemma eZ_conj {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    starRingEnd ℂ (eZ p x) = eZ p (-x) := by
  have hmul : eZ p x * eZ p (-x) = 1 := by
    rw [← eZ_add, add_neg_cancel, eZ_zero]
  have hnorm : ‖eZ p x‖ = 1 := by
    unfold eZ
    have hre : (2 * Real.pi * Complex.I * ((x.val : ℕ) : ℂ) / (p : ℂ)) =
        (((2 * Real.pi * (x.val : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hre, Complex.norm_exp_ofReal_mul_I]
  have hconj_mul : eZ p x * starRingEnd ℂ (eZ p x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
  have hne : eZ p x ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  exact mul_left_cancel₀ hne (hconj_mul.trans hmul.symm)

private lemma eZ_ne_one {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    eZ p a ≠ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have ha_pos : 0 < a.val := Nat.pos_of_ne_zero fun h0 => ha ((ZMod.val_eq_zero a).mp h0)
  have ha_lt : a.val < p := a.val_lt
  intro h1
  unfold eZ at h1
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    have : Real.pi ≠ 0 := Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr this)) Complex.I_ne_zero
  have hceq : ((a.val : ℂ) / (p : ℂ)) = (k : ℂ) := by
    apply mul_left_cancel₀ hpi
    calc
      2 * Real.pi * Complex.I * ((a.val : ℂ) / (p : ℂ))
          = 2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) := by ring
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      _ = 2 * Real.pi * Complex.I * (k : ℂ) := by ring
  have hreq : (a.val : ℝ) / (p : ℝ) = (k : ℝ) := by
    apply Complex.ofReal_injective
    push_cast
    exact hceq
  have hgt0 : (0 : ℝ) < (k : ℝ) := by
    rw [← hreq]; exact div_pos (by exact_mod_cast ha_pos) hp_pos
  have hlt1 : (k : ℝ) < 1 := by
    rw [← hreq, div_lt_one hp_pos]; exact_mod_cast ha_lt
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hgt0
  have hk1 : k < (1 : ℤ) := by exact_mod_cast hlt1
  omega

private lemma sum_eZ_mul {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    ∑ t : ZMod p, eZ p (t * a) = if a = 0 then (p : ℂ) else 0 := by
  split_ifs with ha
  · subst ha
    simp [eZ_zero, ZMod.card]
  · have hshift : eZ p a * ∑ t : ZMod p, eZ p (t * a) = ∑ t : ZMod p, eZ p (t * a) := by
      rw [Finset.mul_sum]
      have hrew : ∀ t : ZMod p, eZ p a * eZ p (t * a) = eZ p ((t + 1) * a) := by
        intro t
        rw [← eZ_add, add_mul, one_mul, add_comm]
      rw [Finset.sum_congr rfl fun t _ => hrew t]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (fun t => eZ p (t * a))
    have hsub : (eZ p a - 1) * ∑ t : ZMod p, eZ p (t * a) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (eZ_ne_one ha))

private lemma norm_sq_complex (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem solution_aux :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H1_R2_H2_R1_H2_R1_H4_R1.H1 := by
  intro p hp ξ
  let S : ZMod p → ZMod p → ℂ := fun r s => ∑ h : ZMod p, eZ p (r * h + s * ξ h)
  let E : ℕ :=
    ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
      (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
        ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card
  -- Identity 1: ∑ r, ∑ s, ‖S r s‖^4 = p^2 * E
  have hM4 : ∑ r : ZMod p, ∑ s : ZMod p, ‖S r s‖ ^ 4 = (p : ℝ) ^ 2 * (E : ℝ) := by
    apply Complex.ofReal_injective
    push_cast
    have hterm : ∀ r s : ZMod p,
        ((‖S r s‖ : ℂ) ^ 4) =
          ∑ q : ZMod p × ZMod p × ZMod p × ZMod p,
            eZ p (r * (q.1 + q.2.1 - q.2.2.1 - q.2.2.2)) *
            eZ p (s * (ξ q.1 + ξ q.2.1 - ξ q.2.2.1 - ξ q.2.2.2)) := by
      intro r s
      have h4 : ((‖S r s‖ : ℂ) ^ 4) = starRingEnd ℂ (S r s) * starRingEnd ℂ (S r s) * S r s * S r s := by
        have h2 : ((‖S r s‖ : ℂ) ^ 2) = S r s * starRingEnd ℂ (S r s) := by
          simpa using norm_sq_complex (S r s)
        calc
          ((‖S r s‖ : ℂ) ^ 4) = (((‖S r s‖ : ℂ) ^ 2) ^ 2) := by ring
          _ = (S r s * starRingEnd ℂ (S r s)) ^ 2 := by rw [h2]
          _ = starRingEnd ℂ (S r s) * starRingEnd ℂ (S r s) * S r s * S r s := by ring
      rw [h4]
      have hconj : starRingEnd ℂ (S r s) = ∑ h : ZMod p, eZ p (-(r * h + s * ξ h)) := by
        simp only [S, map_sum, eZ_conj]
      rw [hconj]
      simp only [S, Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h1 _ =>
        Finset.sum_congr rfl fun h2 _ =>
          Finset.sum_congr rfl fun h3 _ =>
            Finset.sum_congr rfl fun h4 _ => ?_
      rw [← eZ_add, ← eZ_add, ← eZ_add, ← eZ_add]
      congr 1
      ring
    simp_rw [hterm]
    have hswap :
        ∑ r : ZMod p, ∑ s : ZMod p, ∑ q : ZMod p × ZMod p × ZMod p × ZMod p,
            eZ p (r * (q.1 + q.2.1 - q.2.2.1 - q.2.2.2)) *
            eZ p (s * (ξ q.1 + ξ q.2.1 - ξ q.2.2.1 - ξ q.2.2.2)) =
          ∑ q : ZMod p × ZMod p × ZMod p × ZMod p,
            (∑ r : ZMod p, eZ p (r * (q.1 + q.2.1 - q.2.2.1 - q.2.2.2))) *
            (∑ s : ZMod p, eZ p (s * (ξ q.1 + ξ q.2.1 - ξ q.2.2.1 - ξ q.2.2.2))) := by
      calc
        ∑ r : ZMod p, ∑ s : ZMod p, ∑ q : ZMod p × ZMod p × ZMod p × ZMod p,
            eZ p (r * (q.1 + q.2.1 - q.2.2.1 - q.2.2.2)) *
            eZ p (s * (ξ q.1 + ξ q.2.1 - ξ q.2.2.1 - ξ q.2.2.2))
            = ∑ r : ZMod p, ∑ q : ZMod p × ZMod p × ZMod p × ZMod p, ∑ s : ZMod p,
                eZ p (r * (q.1 + q.2.1 - q.2.2.1 - q.2.2.2)) *
                eZ p (s * (ξ q.1 + ξ q.2.1 - ξ q.2.2.1 - ξ q.2.2.2)) := by
              refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
        _ = ∑ q : ZMod p × ZMod p × ZMod p × ZMod p, ∑ r : ZMod p, ∑ s : ZMod p,
                eZ p (r * (q.1 + q.2.1 - q.2.2.1 - q.2.2.2)) *
                eZ p (s * (ξ q.1 + ξ q.2.1 - ξ q.2.2.1 - ξ q.2.2.2)) := Finset.sum_comm
        _ = ∑ q : ZMod p × ZMod p × ZMod p × ZMod p,
              (∑ r : ZMod p, eZ p (r * (q.1 + q.2.1 - q.2.2.1 - q.2.2.2))) *
              (∑ s : ZMod p, eZ p (s * (ξ q.1 + ξ q.2.1 - ξ q.2.2.1 - ξ q.2.2.2))) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
    rw [hswap]
    simp_rw [sum_eZ_mul]
    have hite : ∀ q : ZMod p × ZMod p × ZMod p × ZMod p,
        (if q.1 + q.2.1 - q.2.2.1 - q.2.2.2 = 0 then (p : ℂ) else 0) *
          (if ξ q.1 + ξ q.2.1 - ξ q.2.2.1 - ξ q.2.2.2 = 0 then (p : ℂ) else 0) =
        if (q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧ ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)
        then (p : ℂ) ^ 2 else 0 := by
      intro q
      have h1 : q.1 + q.2.1 - q.2.2.1 - q.2.2.2 = 0 ↔ q.1 + q.2.1 = q.2.2.1 + q.2.2.2 := by
        constructor <;> intro h <;> linear_combination h
      have h2 : ξ q.1 + ξ q.2.1 - ξ q.2.2.1 - ξ q.2.2.2 = 0 ↔
          ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2 := by
        constructor <;> intro h <;> linear_combination h
      simp only [h1, h2]
      by_cases hp1 : q.1 + q.2.1 = q.2.2.1 + q.2.2.2 <;>
        by_cases hp2 : ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2 <;>
        simp [hp1, hp2, sq]
    simp_rw [hite]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Identity 2: ∑ r, ∑ s, ‖S r s‖^2 = p^3
  have hM2 : ∑ r : ZMod p, ∑ s : ZMod p, ‖S r s‖ ^ 2 = (p : ℝ) ^ 3 := by
    apply Complex.ofReal_injective
    push_cast
    have hterm : ∀ r s : ZMod p,
        ((‖S r s‖ : ℂ) ^ 2) =
          ∑ q : ZMod p × ZMod p,
            eZ p (r * (q.1 - q.2)) * eZ p (s * (ξ q.1 - ξ q.2)) := by
      intro r s
      have h2 : ((‖S r s‖ : ℂ) ^ 2) = starRingEnd ℂ (S r s) * S r s := by
        rw [mul_comm]; simpa using norm_sq_complex (S r s)
      rw [h2]
      have hconj : starRingEnd ℂ (S r s) = ∑ h : ZMod p, eZ p (-(r * h + s * ξ h)) := by
        simp only [S, map_sum, eZ_conj]
      rw [hconj]
      simp only [S, Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h1 _ =>
        Finset.sum_congr rfl fun h2 _ => ?_
      rw [← eZ_add, ← eZ_add]
      congr 1
      ring
    simp_rw [hterm]
    have hswap :
        ∑ r : ZMod p, ∑ s : ZMod p, ∑ q : ZMod p × ZMod p,
            eZ p (r * (q.1 - q.2)) * eZ p (s * (ξ q.1 - ξ q.2)) =
          ∑ q : ZMod p × ZMod p,
            (∑ r : ZMod p, eZ p (r * (q.1 - q.2))) *
            (∑ s : ZMod p, eZ p (s * (ξ q.1 - ξ q.2))) := by
      calc
        ∑ r : ZMod p, ∑ s : ZMod p, ∑ q : ZMod p × ZMod p,
            eZ p (r * (q.1 - q.2)) * eZ p (s * (ξ q.1 - ξ q.2))
            = ∑ r : ZMod p, ∑ q : ZMod p × ZMod p, ∑ s : ZMod p,
                eZ p (r * (q.1 - q.2)) * eZ p (s * (ξ q.1 - ξ q.2)) :=
              Finset.sum_congr rfl fun r _ => Finset.sum_comm
        _ = ∑ q : ZMod p × ZMod p, ∑ r : ZMod p, ∑ s : ZMod p,
                eZ p (r * (q.1 - q.2)) * eZ p (s * (ξ q.1 - ξ q.2)) := Finset.sum_comm
        _ = ∑ q : ZMod p × ZMod p,
              (∑ r : ZMod p, eZ p (r * (q.1 - q.2))) *
              (∑ s : ZMod p, eZ p (s * (ξ q.1 - ξ q.2))) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
    rw [hswap]
    simp_rw [sum_eZ_mul]
    rw [Fintype.sum_prod_type]
    have hdiag : ∀ h1 : ZMod p,
        ∑ h2 : ZMod p,
          (if h1 - h2 = 0 then (p : ℂ) else 0) * (if ξ h1 - ξ h2 = 0 then (p : ℂ) else 0) =
        (p : ℂ) ^ 2 := by
      intro h1
      have hrew : ∀ h2 : ZMod p,
          (if h1 - h2 = 0 then (p : ℂ) else 0) * (if ξ h1 - ξ h2 = 0 then (p : ℂ) else 0) =
          if h2 = h1 then (p : ℂ) ^ 2 else 0 := by
        intro h2
        by_cases heq : h2 = h1
        · subst heq; simp [sq]
        · have hne : h1 - h2 ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
          simp [hne, heq]
      simp_rw [hrew]
      simp
    simp_rw [hdiag]
    simp [ZMod.card, pow_succ]
    ring
  -- Slice s = 0
  have hS0 : ∀ r : ZMod p, S r 0 = if r = 0 then (p : ℂ) else 0 := by
    intro r
    have hrew : S r 0 = ∑ h : ZMod p, eZ p (h * r) := by
      refine Finset.sum_congr rfl fun h _ => ?_
      simp [mul_comm]
    rw [hrew, sum_eZ_mul]
  have hslice4 : ∑ r : ZMod p, ‖S r 0‖ ^ 4 = (p : ℝ) ^ 4 := by
    have hrew : ∀ r : ZMod p, ‖S r 0‖ ^ 4 = if r = 0 then (p : ℝ) ^ 4 else 0 := by
      intro r
      rw [hS0 r]
      split_ifs <;> simp
    simp_rw [hrew]
    simp
  -- Nonempty set of (r, s) with s ≠ 0
  set U : Finset (ZMod p × ZMod p) := Finset.univ.filter (fun x => x.2 ≠ 0)
  have hU_ne : U.Nonempty := by
    refine ⟨(0, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    haveI : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (Fact.out : p.Prime).ne_one
    exact one_ne_zero
  obtain ⟨⟨r₀, s₀⟩, hmem₀, hmax⟩ := Finset.exists_max_image U (fun x => ‖S x.1 x.2‖ ^ 2) hU_ne
  have hs₀ : s₀ ≠ 0 := (Finset.mem_filter.mp hmem₀).2
  have hU4 : ∑ x ∈ U, ‖S x.1 x.2‖ ^ 4 = (p : ℝ) ^ 2 * (E : ℝ) - (p : ℝ) ^ 4 := by
    have htot : ∑ x : ZMod p × ZMod p, ‖S x.1 x.2‖ ^ 4 = (p : ℝ) ^ 2 * (E : ℝ) := by
      rw [Fintype.sum_prod_type]; exact hM4
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod p × ZMod p))
      (fun x => x.2 ≠ 0) (fun x => ‖S x.1 x.2‖ ^ 4)
    have hzero : ∑ x ∈ Finset.univ.filter (fun x : ZMod p × ZMod p => ¬ x.2 ≠ 0), ‖S x.1 x.2‖ ^ 4 =
        (p : ℝ) ^ 4 := by
      have heq : Finset.univ.filter (fun x : ZMod p × ZMod p => ¬ x.2 ≠ 0) =
          Finset.univ.image (fun r : ZMod p => (r, (0 : ZMod p))) := by
        ext ⟨r, s⟩
        simp [eq_comm]
      rw [heq, Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]
      exact hslice4
    dsimp only [U]
    linarith
  have hU2_le : ∑ x ∈ U, ‖S x.1 x.2‖ ^ 2 ≤ (p : ℝ) ^ 3 := by
    calc
      ∑ x ∈ U, ‖S x.1 x.2‖ ^ 2
          ≤ ∑ x : ZMod p × ZMod p, ‖S x.1 x.2‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun x => by positivity
      _ = ∑ r : ZMod p, ∑ s : ZMod p, ‖S r s‖ ^ 2 := Fintype.sum_prod_type _
      _ = (p : ℝ) ^ 3 := hM2
  have hbound : (p : ℝ) ^ 2 * (E : ℝ) - (p : ℝ) ^ 4 ≤ (p : ℝ) ^ 3 * ‖S r₀ s₀‖ ^ 2 := by
    calc
      (p : ℝ) ^ 2 * (E : ℝ) - (p : ℝ) ^ 4
          = ∑ x ∈ U, ‖S x.1 x.2‖ ^ 4 := hU4.symm
      _ = ∑ x ∈ U, ‖S x.1 x.2‖ ^ 2 * ‖S x.1 x.2‖ ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => by ring
      _ ≤ ∑ x ∈ U, ‖S r₀ s₀‖ ^ 2 * ‖S x.1 x.2‖ ^ 2 := by
          refine Finset.sum_le_sum fun x hx =>
            mul_le_mul_of_nonneg_right (hmax x hx) (by positivity)
      _ = ‖S r₀ s₀‖ ^ 2 * ∑ x ∈ U, ‖S x.1 x.2‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖S r₀ s₀‖ ^ 2 * (p : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hU2_le (by positivity)
      _ = (p : ℝ) ^ 3 * ‖S r₀ s₀‖ ^ 2 := by ring
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 := sq_pos_of_pos hp_pos
  refine ⟨r₀, s₀, hs₀, ?_⟩
  have hmul : (p : ℝ) ^ 2 * ((E : ℝ) - (p : ℝ) ^ 2) ≤ (p : ℝ) ^ 2 * ((p : ℝ) * ‖S r₀ s₀‖ ^ 2) := by
    nlinarith
  exact le_of_mul_le_mul_left hmul hp2_pos

end OMA.Proof_Erdos142_Up80392_H1

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H1_R2_H2_R1_H2_R1_H4_R1.H1 :=
  OMA.Proof_Erdos142_Up80392_H1.solution_aux
