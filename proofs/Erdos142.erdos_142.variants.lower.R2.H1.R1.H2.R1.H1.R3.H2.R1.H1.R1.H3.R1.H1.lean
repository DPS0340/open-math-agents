import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H2_R1_H1_R1_H3_R1

open Finset
open scoped BigOperators

namespace AveragedGowersCS

variable {p : ℕ} [NeZero p]

private lemma exp_eq_stdAddChar (a : ZMod p) :
    Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) =
      (ZMod.stdAddChar a : ℂ) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

private lemma norm_sq_eq_mul_conj (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private noncomputable def Ssum (g : ZMod p → ℝ) (φ : ZMod p → ZMod p) : ℝ :=
  ∑ h : ZMod p, ‖∑ x : ZMod p, ((g x * g (x + h) : ℝ) : ℂ) * ZMod.stdAddChar (x * φ h)‖ ^ 2

private noncomputable def shiftProd (g : ZMod p → ℝ) (u s : ZMod p) : ℝ := g s * g (s - u)

private noncomputable def Gaux (g : ZMod p → ℝ) (φ : ZMod p → ZMod p) (u x : ZMod p) : ℂ :=
  ∑ h : ZMod p, (shiftProd g u (x + h) : ℂ) * ZMod.stdAddChar (u * φ h)

private noncomputable def Caux (g : ZMod p → ℝ) (u v : ZMod p) : ℝ :=
  ∑ s : ZMod p, shiftProd g u s * shiftProd g u (s + v)

private noncomputable def Daux (φ : ZMod p → ZMod p) (u v : ZMod p) : ℂ :=
  ∑ h : ZMod p, ZMod.stdAddChar (u * (φ h - φ (h + v)))

private lemma ssum_expand (g : ZMod p → ℝ) (φ : ZMod p → ZMod p) :
    ((Ssum g φ : ℝ) : ℂ) = ∑ u : ZMod p, ∑ x : ZMod p, ((g x * g (x - u) : ℝ) : ℂ) * Gaux g φ u x := by
  rw [Ssum, Complex.ofReal_sum]
  simp_rw [norm_sq_eq_mul_conj, map_sum, map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj,
    sum_mul_sum]
  simp_rw [Gaux, mul_sum]
  symm
  rw [sum_comm]
  refine (sum_congr rfl fun x _ => sum_comm).trans ?_
  rw [sum_comm]
  refine sum_congr rfl fun h _ => sum_congr rfl fun x _ => ?_
  conv_rhs => rw [← Equiv.sum_comp (Equiv.subLeft x)]
  refine sum_congr rfl fun u _ => ?_
  simp only [Equiv.subLeft_apply, shiftProd]
  rw [show x - u + h = x + h - u by ring]
  have hc : (ZMod.stdAddChar (x * φ h) : ℂ) * ZMod.stdAddChar (-((x - u) * φ h)) =
      ZMod.stdAddChar (u * φ h) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  push_cast
  linear_combination (-((g x : ℂ) * g (x + h) * g (x - u) * g (x + h - u))) * hc

private lemma ssum_le_sum_norm (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) (φ : ZMod p → ZMod p) :
    Ssum g φ ≤ ∑ u : ZMod p, ∑ x : ZMod p, ‖Gaux g φ u x‖ := by
  have hS : 0 ≤ Ssum g φ := by unfold Ssum; positivity
  rw [← Real.norm_of_nonneg hS, ← Complex.norm_real, ssum_expand]
  refine (norm_sum_le _ _).trans (sum_le_sum fun u _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have := mul_le_one₀ (hg x) (abs_nonneg _) (hg (x - u))
  exact mul_le_of_le_one_left (norm_nonneg _) this

private lemma double_sum_sq_le (a : ZMod p → ZMod p → ℝ) :
    (∑ u : ZMod p, ∑ x : ZMod p, a u x) ^ 2 ≤ (p : ℝ) ^ 2 * ∑ u : ZMod p, ∑ x : ZMod p, a u x ^ 2 := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (ZMod p))) (f := fun u => ∑ x, a u x)
  have h2 : ∀ u, (∑ x, a u x) ^ 2 ≤ (p : ℝ) * ∑ x, a u x ^ 2 := fun u => by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (ZMod p))) (f := fun x => a u x)
    simpa [ZMod.card] using this
  simp only [card_univ, ZMod.card] at h1
  calc _ ≤ _ := h1
    _ ≤ (p : ℝ) * ∑ u : ZMod p, ((p : ℝ) * ∑ x, a u x ^ 2) := by
        gcongr with u; exact h2 u
    _ = _ := by rw [← mul_sum]; ring

private lemma gaux_norm_sq_expand (g : ZMod p → ℝ) (φ : ZMod p → ZMod p) (u : ZMod p) :
    ((∑ x : ZMod p, ‖Gaux g φ u x‖ ^ 2 : ℝ) : ℂ) = ∑ v : ZMod p, (Caux g u v : ℂ) * Daux φ u v := by
  rw [Complex.ofReal_sum]
  simp_rw [norm_sq_eq_mul_conj, Gaux, map_sum, map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj,
    sum_mul_sum]
  simp_rw [Caux, Daux, Complex.ofReal_sum, sum_mul_sum]
  rw [sum_comm]
  symm
  rw [sum_comm]
  refine (sum_congr rfl fun s _ => sum_comm).trans ?_
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  conv_rhs => rw [← Equiv.sum_comp (Equiv.subRight h)]
  refine sum_congr rfl fun s _ => ?_
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft h)]
  refine sum_congr rfl fun v _ => ?_
  simp only [Equiv.subRight_apply, Equiv.coe_addLeft]
  rw [sub_add_cancel, show s - h + (h + v) = s + v by ring]
  have hc : (ZMod.stdAddChar (u * φ h) : ℂ) * ZMod.stdAddChar (-(u * φ (h + v))) =
      ZMod.stdAddChar (u * (φ h - φ (h + v))) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  push_cast
  linear_combination (-((shiftProd g u s : ℂ) * shiftProd g u (s + v))) * hc

private lemma cs_prod (a b : ZMod p → ZMod p → ℝ) :
    (∑ u : ZMod p, ∑ v : ZMod p, a u v * b u v) ^ 2 ≤
      (∑ u : ZMod p, ∑ v : ZMod p, a u v ^ 2) * ∑ u : ZMod p, ∑ v : ZMod p, b u v ^ 2 := by
  have := sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod p × ZMod p))
    (fun q => a q.1 q.2) (fun q => b q.1 q.2)
  simpa only [Fintype.sum_prod_type] using this

private lemma gaux_fourth_bound (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) (φ : ZMod p → ZMod p) :
    (∑ u : ZMod p, ∑ x : ZMod p, ‖Gaux g φ u x‖ ^ 2) ^ 2 ≤
      (p : ℝ) ^ 4 * ∑ u : ZMod p, ∑ v : ZMod p, ‖Daux φ u v‖ ^ 2 := by
  have hT : ∑ u : ZMod p, ∑ x : ZMod p, ‖Gaux g φ u x‖ ^ 2 ≤
      ∑ u : ZMod p, ∑ v : ZMod p, |Caux g u v| * ‖Daux φ u v‖ := by
    refine sum_le_sum fun u _ => ?_
    rw [← Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ∑ x, ‖Gaux g φ u x‖ ^ 2),
      ← Complex.norm_real, gaux_norm_sq_expand]
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun v _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hsp : ∀ u s, |shiftProd g u s| ≤ 1 := fun u s => by
    rw [shiftProd, abs_mul]; exact mul_le_one₀ (hg s) (abs_nonneg _) (hg _)
  have hC : ∀ u v, Caux g u v ^ 2 ≤ (p : ℝ) ^ 2 := fun u v => by
    have h1 : |Caux g u v| ≤ p := by
      rw [Caux]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ s : ZMod p, |shiftProd g u s * shiftProd g u (s + v)| ≤ ∑ s : ZMod p, (1 : ℝ) :=
            sum_le_sum fun s _ => by
              rw [abs_mul]; exact mul_le_one₀ (hsp u s) (abs_nonneg _) (hsp u _)
        _ = p := by simp [ZMod.card]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hCsum : ∑ u : ZMod p, ∑ v : ZMod p, |Caux g u v| ^ 2 ≤ (p : ℝ) ^ 4 := by
    calc ∑ u : ZMod p, ∑ v : ZMod p, |Caux g u v| ^ 2 ≤ ∑ u : ZMod p, ∑ v : ZMod p, (p : ℝ) ^ 2 :=
          sum_le_sum fun u _ => sum_le_sum fun v _ => by rw [sq_abs]; exact hC u v
      _ = (p : ℝ) ^ 4 := by simp [ZMod.card]; ring
  calc (∑ u : ZMod p, ∑ x : ZMod p, ‖Gaux g φ u x‖ ^ 2) ^ 2
      ≤ (∑ u : ZMod p, ∑ v : ZMod p, |Caux g u v| * ‖Daux φ u v‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hT 2
    _ ≤ (∑ u : ZMod p, ∑ v : ZMod p, |Caux g u v| ^ 2) * ∑ u : ZMod p, ∑ v : ZMod p, ‖Daux φ u v‖ ^ 2 :=
        cs_prod _ _
    _ ≤ (p : ℝ) ^ 4 * ∑ u : ZMod p, ∑ v : ZMod p, ‖Daux φ u v‖ ^ 2 := by
        gcongr

private lemma daux_orthog (φ : ZMod p → ZMod p) :
    ∑ u : ZMod p, ∑ v : ZMod p, ‖Daux φ u v‖ ^ 2 = (p : ℝ) *
      ((univ.filter (fun t : ZMod p × ZMod p × ZMod p =>
        φ t.2.1 + φ (t.2.2 + t.1) = φ (t.2.1 + t.1) + φ t.2.2)).card : ℝ) := by
  classical
  apply Complex.ofReal_injective
  simp_rw [Complex.ofReal_sum]
  simp_rw [norm_sq_eq_mul_conj, Daux, map_sum, ← AddChar.map_neg_eq_conj, sum_mul_sum,
    ← AddChar.map_add_eq_mul]
  have hw : ∀ u v h h' : ZMod p, u * (φ h - φ (h + v)) + -(u * (φ h' - φ (h' + v))) =
      u * (φ h + φ (h' + v) - (φ (h + v) + φ h')) := by intros; ring
  simp_rw [hw]
  rw [sum_comm]
  have h2 : ∀ v : ZMod p, ∑ u : ZMod p, ∑ h : ZMod p, ∑ h' : ZMod p,
      (ZMod.stdAddChar (u * (φ h + φ (h' + v) - (φ (h + v) + φ h'))) : ℂ) =
      ∑ h : ZMod p, ∑ h' : ZMod p,
        if φ h + φ (h' + v) = φ (h + v) + φ h' then (p : ℂ) else 0 := by
    intro v
    rw [sum_comm]
    refine sum_congr rfl fun h _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun h' _ => ?_
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
    simp only [sub_eq_zero, Nat.cast_ite, Nat.cast_zero]
  simp_rw [h2]
  rw [card_filter]
  push_cast
  simp only [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun v _ => sum_congr rfl fun h _ =>
    sum_congr rfl fun h' _ => ?_
  split_ifs <;> simp

private lemma triples_le_quadruples (φ : ZMod p → ZMod p) :
    (univ.filter (fun t : ZMod p × ZMod p × ZMod p =>
        φ t.2.1 + φ (t.2.2 + t.1) = φ (t.2.1 + t.1) + φ t.2.2)).card ≤
      ((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
            (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
              φ r.1 + φ r.2.1 = φ r.2.2.1 + φ r.2.2.2)).card := by
  refine card_le_card_of_injOn (fun t => (t.2.1, t.2.2 + t.1, t.2.1 + t.1, t.2.2)) ?_ ?_
  · intro t ht
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht ⊢
    exact ⟨by ring, ht⟩
  · intro t _ t' _ htt
    simp only [Prod.mk.injEq] at htt
    obtain ⟨h1, _, h3, h4⟩ := htt
    have e1 : t.1 = t'.1 := by
      have := h3; rw [h1] at this; exact add_left_cancel this
    exact Prod.ext e1 (Prod.ext h1 h4)

private lemma one_fold_fourth (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) (φ : ZMod p → ZMod p) :
    Ssum g φ ^ 4 ≤ (p : ℝ) ^ 9 *
      ((((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          φ r.1 + φ r.2.1 = φ r.2.2.1 + φ r.2.2.2)).card : ℕ) : ℝ) := by
  have hS0 : 0 ≤ Ssum g φ := by unfold Ssum; positivity
  have hA := ssum_le_sum_norm g hg φ
  have hA2 := double_sum_sq_le (fun u x => ‖Gaux g φ u x‖)
  have hB := gaux_fourth_bound g hg φ
  rw [daux_orthog] at hB
  have hNQ := (Nat.cast_le (α := ℝ)).2 (triples_le_quadruples φ)
  have h1 : Ssum g φ ^ 2 ≤ (p : ℝ) ^ 2 * ∑ u : ZMod p, ∑ x : ZMod p, ‖Gaux g φ u x‖ ^ 2 :=
    (pow_le_pow_left₀ hS0 hA 2).trans hA2
  have h3 : (Ssum g φ ^ 2) ^ 2 ≤ ((p : ℝ) ^ 2 * ∑ u : ZMod p, ∑ x : ZMod p, ‖Gaux g φ u x‖ ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  calc Ssum g φ ^ 4 = (Ssum g φ ^ 2) ^ 2 := by ring
    _ ≤ ((p : ℝ) ^ 2 * ∑ u : ZMod p, ∑ x : ZMod p, ‖Gaux g φ u x‖ ^ 2) ^ 2 := h3
    _ = (p : ℝ) ^ 4 * (∑ u : ZMod p, ∑ x : ZMod p, ‖Gaux g φ u x‖ ^ 2) ^ 2 := by ring
    _ ≤ (p : ℝ) ^ 4 * ((p : ℝ) ^ 4 * ((p : ℝ) *
          ((univ.filter (fun t : ZMod p × ZMod p × ZMod p =>
            φ t.2.1 + φ (t.2.2 + t.1) = φ (t.2.1 + t.1) + φ t.2.2)).card : ℝ))) := by gcongr
    _ ≤ (p : ℝ) ^ 4 * ((p : ℝ) ^ 4 * ((p : ℝ) *
          ((((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
            (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
              φ r.1 + φ r.2.1 = φ r.2.2.1 + φ r.2.2.2)).card : ℕ) : ℝ))) := by gcongr
    _ = _ := by ring

private lemma sum_fourth_le (S : ZMod p → ℝ) (hS : ∀ h, 0 ≤ S h) :
    (∑ h : ZMod p, S h) ^ 4 ≤ (p : ℝ) ^ 3 * ∑ h : ZMod p, S h ^ 4 := by
  have hcs1 : (∑ h : ZMod p, S h) ^ 2 ≤ (p : ℝ) * ∑ h : ZMod p, S h ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (ZMod p))) (f := S)
    simpa [ZMod.card] using this
  have hcs2 : (∑ h : ZMod p, S h ^ 2) ^ 2 ≤ (p : ℝ) * ∑ h : ZMod p, (S h ^ 2) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (ZMod p))) (f := fun h => S h ^ 2)
    simpa [ZMod.card] using this
  calc (∑ h : ZMod p, S h) ^ 4 = ((∑ h : ZMod p, S h) ^ 2) ^ 2 := by ring
    _ ≤ ((p : ℝ) * ∑ h : ZMod p, S h ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hcs1 2
    _ = (p : ℝ) ^ 2 * (∑ h : ZMod p, S h ^ 2) ^ 2 := by ring
    _ ≤ (p : ℝ) ^ 2 * ((p : ℝ) * ∑ h : ZMod p, (S h ^ 2) ^ 2) := by gcongr
    _ = (p : ℝ) ^ 3 * ∑ h : ZMod p, S h ^ 4 := by
        rw [show (∑ h : ZMod p, (S h ^ 2) ^ 2) = ∑ h : ZMod p, S h ^ 4 by
          refine sum_congr rfl fun h _ => by ring]
        ring

end AveragedGowersCS

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H2_R1_H1_R1_H3_R1.H1 := by
  intro p _ f θ hf hθ ξ hspec
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  let f₁ : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
  have hf₁ : ∀ h₁ x, |f₁ h₁ x| ≤ 1 := fun h₁ x => by
    dsimp [f₁]
    rw [abs_mul]
    exact mul_le_one₀ (hf x) (abs_nonneg _) (hf (x + h₁))
  have hslice_eq : ∀ h₁ : ZMod p,
      (∑ h₂ : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) =
      AveragedGowersCS.Ssum (f₁ h₁) (ξ h₁) := by
    intro h₁
    unfold AveragedGowersCS.Ssum
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    congr 2
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [AveragedGowersCS.exp_eq_stdAddChar]
    congr 1
    dsimp [f₁]
    rw [show x + h₂ + h₁ = x + h₁ + h₂ by ring]
    push_cast
    ring
  simp_rw [hslice_eq] at hspec
  let Q : ZMod p → ℝ := fun h₁ =>
    ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
      (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
        ξ h₁ r.1 + ξ h₁ r.2.1 = ξ h₁ r.2.2.1 + ξ h₁ r.2.2.2)).card : ℕ) : ℝ)
  have hS_nonneg : ∀ h₁ : ZMod p, 0 ≤ AveragedGowersCS.Ssum (f₁ h₁) (ξ h₁) := by
    intro h₁; unfold AveragedGowersCS.Ssum; positivity
  have h1fold : ∀ h₁ : ZMod p, AveragedGowersCS.Ssum (f₁ h₁) (ξ h₁) ^ 4 ≤ (p : ℝ) ^ 9 * Q h₁ :=
    fun h₁ => AveragedGowersCS.one_fold_fourth (f₁ h₁) (hf₁ h₁) (ξ h₁)
  have hpow4 : ((p : ℝ) ^ 4 * θ) ^ 4 ≤ (∑ h₁ : ZMod p, AveragedGowersCS.Ssum (f₁ h₁) (ξ h₁)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hspec 4
  have hchain : (p : ℝ) ^ 12 * (θ ^ 4 * (p : ℝ) ^ 4) ≤ (p : ℝ) ^ 12 * ∑ h₁ : ZMod p, Q h₁ := by
    calc (p : ℝ) ^ 12 * (θ ^ 4 * (p : ℝ) ^ 4)
        = ((p : ℝ) ^ 4 * θ) ^ 4 := by ring
      _ ≤ (∑ h₁ : ZMod p, AveragedGowersCS.Ssum (f₁ h₁) (ξ h₁)) ^ 4 := hpow4
      _ ≤ (p : ℝ) ^ 3 * ∑ h₁ : ZMod p, AveragedGowersCS.Ssum (f₁ h₁) (ξ h₁) ^ 4 :=
          AveragedGowersCS.sum_fourth_le _ hS_nonneg
      _ ≤ (p : ℝ) ^ 3 * ∑ h₁ : ZMod p, ((p : ℝ) ^ 9 * Q h₁) := by
          gcongr with h₁; exact h1fold h₁
      _ = (p : ℝ) ^ 12 * ∑ h₁ : ZMod p, Q h₁ := by
          rw [← Finset.mul_sum]; ring
  exact le_of_mul_le_mul_left hchain (by positivity)
