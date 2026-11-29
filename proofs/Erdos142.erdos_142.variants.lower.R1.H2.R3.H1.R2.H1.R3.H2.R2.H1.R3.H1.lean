import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R3
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R3.H2.R2.H1.R3.H1

Standard 4-AP generalized von Neumann theorem on `ZMod p` (`p` prime):
1. Since `E` is 4-AP-free and `2 ≤ α ^ 3 * p`, we have `E.card < p` and hence `5 ≤ p` (so `1, 2, 3`
   are invertible in `ZMod p`).
2. The 4-AP count of `1_E` equals `E.card = p * α ≤ p ^ 2 * α ^ 4 / 2`, while the constant `α` count
   equals `p ^ 2 * α ^ 4`. Telescoping into 4 multilinear terms `T₀, T₁, T₂, T₃` with `f = 1_E - α`
   in one slot and 1-bounded functions in the remaining three slots yields `|T_j| ≥ p ^ 2 * (α ^ 4 / 8)`
   for some `j ∈ {0, 1, 2, 3}`.
3. Applying the 1-step Cauchy-Schwarz elimination lemma three times bounds `T_j ^ 8` by `p ^ 12` times
   the `U^3` Gowers box sum of `f`, yielding `(p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 ≤ U3`.
-/

namespace OMA.Proof_Erdos142_Up95052_H1

open Finset
open scoped BigOperators

private def Δ {q : ℕ} (h : ZMod q) (F : ZMod q → ℝ) : ZMod q → ℝ :=
  fun x => F x * F (x + h)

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
  simpa using cauchy_schwarz_univ (fun _ : ι => (1 : ℝ)) a

private lemma cs_elim {q : ℕ} [Fact q.Prime]
    (G : ZMod q → ZMod q → ℝ) (g : ZMod q → ℝ) (c : ZMod q)
    (hg : ∀ u, |g u| ≤ 1) :
    (∑ x : ZMod q, ∑ d : ZMod q, G x d * g (x + c * d)) ^ 2 ≤
      (q : ℝ) * ∑ h : ZMod q, ∑ x : ZMod q, ∑ d : ZMod q, G x d * G (x - c * h) (d + h) := by
  have hrewrite : ∑ x : ZMod q, ∑ d : ZMod q, G x d * g (x + c * d) =
      ∑ u : ZMod q, g u * (∑ d : ZMod q, G (u - c * d) d) := by
    rw [Finset.sum_comm]
    have hinner : ∀ d : ZMod q, ∑ x : ZMod q, G x d * g (x + c * d) =
        ∑ u : ZMod q, g u * G (u - c * d) d := by
      intro d
      refine Fintype.sum_equiv (Equiv.addRight (c * d)) _ _ fun x => ?_
      simp [Equiv.addRight, mul_comm]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
  rw [hrewrite]
  have hcs := cauchy_schwarz_univ g (fun u => ∑ d : ZMod q, G (u - c * d) d)
  have hg_sq : ∑ u : ZMod q, (g u) ^ 2 ≤ (q : ℝ) := by
    calc ∑ u : ZMod q, (g u) ^ 2 ≤ ∑ _u : ZMod q, (1 : ℝ) := by
          refine Finset.sum_le_sum fun u _ => ?_
          have h1 : |g u| ^ 2 ≤ 1 ^ 2 := by nlinarith [hg u, abs_nonneg (g u)]
          simpa [sq_abs] using h1
      _ = (q : ℝ) := by simp [ZMod.card]
  have hnn : (0 : ℝ) ≤ ∑ u : ZMod q, (∑ d : ZMod q, G (u - c * d) d) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdouble : ∑ u : ZMod q, (∑ d : ZMod q, G (u - c * d) d) ^ 2 =
      ∑ h : ZMod q, ∑ x : ZMod q, ∑ d : ZMod q, G x d * G (x - c * h) (d + h) := by
    have hsq : ∀ u : ZMod q, (∑ d : ZMod q, G (u - c * d) d) ^ 2 =
        ∑ d : ZMod q, ∑ h : ZMod q, G (u - c * d) d * G (u - c * (d + h)) (d + h) := by
      intro u
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      exact (Fintype.sum_equiv (Equiv.addLeft d) _ _ fun _ => rfl).symm
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hswap : ∑ d : ZMod q, ∑ u : ZMod q, ∑ h : ZMod q,
        G (u - c * d) d * G (u - c * (d + h)) (d + h) =
        ∑ h : ZMod q, ∑ d : ZMod q, ∑ u : ZMod q,
          G (u - c * d) d * G (u - c * (d + h)) (d + h) := by
      trans (∑ d : ZMod q, ∑ h : ZMod q, ∑ u : ZMod q,
          G (u - c * d) d * G (u - c * (d + h)) (d + h))
      · refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun h _ => ?_
    trans (∑ d : ZMod q, ∑ x : ZMod q, G x d * G (x - c * h) (d + h))
    · refine Finset.sum_congr rfl fun d _ => ?_
      refine (Fintype.sum_equiv (Equiv.addRight (c * d)) _ _ fun x => ?_).symm
      have heq1 : x + c * d - c * d = x := by ring
      have heq2 : x + c * d - c * (d + h) = x - c * h := by ring
      change G x d * G (x - c * h) (d + h) =
        G (x + c * d - c * d) d * G (x + c * d - c * (d + h)) (d + h)
      rw [heq1, heq2]
    · exact Finset.sum_comm
  rw [← hdouble]
  exact hcs.trans (mul_le_mul_of_nonneg_right hg_sq hnn)

private lemma cs_elim_reindex3 {q : ℕ} [Fact q.Prime]
    (F g₁ g₂ g₃ : ZMod q → ℝ) (c₁ c₂ c₃ : ZMod q)
    (hc₃ : c₃ ≠ 0) (hg₃ : ∀ u, |g₃ u| ≤ 1) :
    (∑ x : ZMod q, ∑ d : ZMod q,
      F x * g₁ (x + c₁ * d) * g₂ (x + c₂ * d) * g₃ (x + c₃ * d)) ^ 2 ≤
      (q : ℝ) * ∑ h : ZMod q, ∑ x : ZMod q, ∑ d : ZMod q,
        Δ h F x *
          Δ ((c₁ - c₃) * ((-c₃)⁻¹ * h)) g₁ (x + c₁ * d) *
          Δ ((c₂ - c₃) * ((-c₃)⁻¹ * h)) g₂ (x + c₂ * d) := by
  have h1 := cs_elim (fun x d => F x * g₁ (x + c₁ * d) * g₂ (x + c₂ * d)) g₃ c₃ hg₃
  refine h1.trans_eq ?_
  congr 1
  have hne : (-c₃)⁻¹ ≠ 0 := inv_ne_zero (neg_ne_zero.mpr hc₃)
  refine (Fintype.sum_equiv (Equiv.mulLeft₀ (-c₃)⁻¹ hne) _ _ fun h => ?_).symm
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [Equiv.mulLeft₀_apply, Δ]
  have h0 : x - c₃ * ((-c₃)⁻¹ * h) = x + h := by
    have hmul : -c₃ * (-c₃)⁻¹ = 1 := mul_inv_cancel₀ (neg_ne_zero.mpr hc₃)
    calc x - c₃ * ((-c₃)⁻¹ * h) = x + (-c₃ * (-c₃)⁻¹) * h := by ring
      _ = x + h := by rw [hmul, one_mul]
  have ha1 : x - c₃ * ((-c₃)⁻¹ * h) + c₁ * (d + (-c₃)⁻¹ * h) =
      x + c₁ * d + (c₁ - c₃) * ((-c₃)⁻¹ * h) := by ring
  have ha2 : x - c₃ * ((-c₃)⁻¹ * h) + c₂ * (d + (-c₃)⁻¹ * h) =
      x + c₂ * d + (c₂ - c₃) * ((-c₃)⁻¹ * h) := by ring
  rw [ha1, ha2, h0]
  ring

private lemma abs_delta_le_one {q : ℕ} {h : ZMod q} {g : ZMod q → ℝ} (hg : ∀ u, |g u| ≤ 1) :
    ∀ u, |Δ h g u| ≤ 1 := by
  intro u
  dsimp only [Δ]
  rw [abs_mul]
  nlinarith [hg u, hg (u + h), abs_nonneg (g u), abs_nonneg (g (u + h))]

private lemma von_neumann_U3 {q : ℕ} [Fact q.Prime]
    (f g₁ g₂ g₃ : ZMod q → ℝ) (c₁ c₂ c₃ : ZMod q)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    (hg₁ : ∀ u, |g₁ u| ≤ 1) (hg₂ : ∀ u, |g₂ u| ≤ 1) (hg₃ : ∀ u, |g₃ u| ≤ 1) :
    (∑ x : ZMod q, ∑ d : ZMod q,
      f x * g₁ (x + c₁ * d) * g₂ (x + c₂ * d) * g₃ (x + c₃ * d)) ^ 8 ≤
      (q : ℝ) ^ 12 *
        ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ x : ZMod q,
          ((f x * f (x + h₁)) * (f (x + h₂) * f (x + h₂ + h₁))) *
          ((f (x + h₃) * f (x + h₃ + h₁)) * (f (x + h₃ + h₂) * f (x + h₃ + h₂ + h₁))) := by
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hcard_q : (Fintype.card (ZMod q) : ℝ) = (q : ℝ) := by simp [ZMod.card]
  -- Step 1: eliminate g₃
  let g₁' (h₃ : ZMod q) := Δ ((c₁ - c₃) * ((-c₃)⁻¹ * h₃)) g₁
  let g₂' (h₃ : ZMod q) := Δ ((c₂ - c₃) * ((-c₃)⁻¹ * h₃)) g₂
  let A₁ (h₃ : ZMod q) := ∑ x : ZMod q, ∑ d : ZMod q,
    Δ h₃ f x * g₁' h₃ (x + c₁ * d) * g₂' h₃ (x + c₂ * d)
  have hstep1 : (∑ x : ZMod q, ∑ d : ZMod q,
      f x * g₁ (x + c₁ * d) * g₂ (x + c₂ * d) * g₃ (x + c₃ * d)) ^ 2 ≤
      (q : ℝ) * ∑ h₃ : ZMod q, A₁ h₃ :=
    cs_elim_reindex3 f g₁ g₂ g₃ c₁ c₂ c₃ hc₃ hg₃
  -- Step 2: eliminate g₂'
  let g₁'' (h₃ h₂ : ZMod q) := Δ ((c₁ - c₂) * ((-c₂)⁻¹ * h₂)) (g₁' h₃)
  let A₂ (h₃ h₂ : ZMod q) := ∑ x : ZMod q, ∑ d : ZMod q,
    Δ h₂ (Δ h₃ f) x * g₁'' h₃ h₂ (x + c₁ * d)
  have hA1_sq : ∀ h₃ : ZMod q, (A₁ h₃) ^ 2 ≤ (q : ℝ) * ∑ h₂ : ZMod q, A₂ h₃ h₂ := by
    intro h₃
    have h := cs_elim_reindex3 (Δ h₃ f) (g₁' h₃) (fun _ => 1) (g₂' h₃)
      c₁ 0 c₂ hc₂ (abs_delta_le_one hg₂)
    simpa [A₁, A₂, g₁'', Δ] using h
  have hstep2 : (∑ x : ZMod q, ∑ d : ZMod q,
      f x * g₁ (x + c₁ * d) * g₂ (x + c₂ * d) * g₃ (x + c₃ * d)) ^ 4 ≤
      (q : ℝ) ^ 4 * ∑ h₃ : ZMod q, ∑ h₂ : ZMod q, A₂ h₃ h₂ := by
    calc (∑ x : ZMod q, ∑ d : ZMod q,
          f x * g₁ (x + c₁ * d) * g₂ (x + c₂ * d) * g₃ (x + c₃ * d)) ^ 4
        = ((∑ x : ZMod q, ∑ d : ZMod q,
            f x * g₁ (x + c₁ * d) * g₂ (x + c₂ * d) * g₃ (x + c₃ * d)) ^ 2) ^ 2 := by ring
      _ ≤ ((q : ℝ) * ∑ h₃ : ZMod q, A₁ h₃) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hstep1 2
      _ = (q : ℝ) ^ 2 * (∑ h₃ : ZMod q, A₁ h₃) ^ 2 := by ring
      _ ≤ (q : ℝ) ^ 2 * ((q : ℝ) * ∑ h₃ : ZMod q, (A₁ h₃) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          simpa [hcard_q] using sq_sum_le_card_mul_sum_sq_univ A₁
      _ ≤ (q : ℝ) ^ 2 * ((q : ℝ) * ∑ h₃ : ZMod q, (q : ℝ) * ∑ h₂ : ZMod q, A₂ h₃ h₂) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h₃ _ => hA1_sq h₃) hq_nn) (sq_nonneg _)
      _ = (q : ℝ) ^ 4 * ∑ h₃ : ZMod q, ∑ h₂ : ZMod q, A₂ h₃ h₂ := by
          rw [← Finset.mul_sum]; ring
  -- Step 3: eliminate g₁''
  let A₃ (h₃ h₂ h₁ : ZMod q) := ∑ x : ZMod q, Δ h₁ (Δ h₂ (Δ h₃ f)) x
  have hA2_sq : ∀ h₃ h₂ : ZMod q, (A₂ h₃ h₂) ^ 2 ≤ (q : ℝ) ^ 2 * ∑ h₁ : ZMod q, A₃ h₃ h₂ h₁ := by
    intro h₃ h₂
    have h := cs_elim_reindex3 (Δ h₂ (Δ h₃ f)) (fun _ => 1) (fun _ => 1) (g₁'' h₃ h₂)
      0 0 c₁ hc₁ (abs_delta_le_one (abs_delta_le_one hg₁))
    have hsimp : (A₂ h₃ h₂) ^ 2 ≤
        (q : ℝ) * ∑ h₁ : ZMod q, ∑ x : ZMod q, ∑ _d : ZMod q, Δ h₁ (Δ h₂ (Δ h₃ f)) x := by
      simpa [A₂, Δ] using h
    refine hsimp.trans_eq ?_
    have hconst : ∀ h₁ : ZMod q,
        ∑ x : ZMod q, ∑ _d : ZMod q, Δ h₁ (Δ h₂ (Δ h₃ f)) x = (q : ℝ) * A₃ h₃ h₂ h₁ := by
      intro h₁
      simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_q, ← Finset.mul_sum]
      rfl
    simp_rw [hconst, ← Finset.mul_sum]
    ring
  have hstep3 : (∑ x : ZMod q, ∑ d : ZMod q,
      f x * g₁ (x + c₁ * d) * g₂ (x + c₂ * d) * g₃ (x + c₃ * d)) ^ 8 ≤
      (q : ℝ) ^ 12 * ∑ h₃ : ZMod q, ∑ h₂ : ZMod q, ∑ h₁ : ZMod q, A₃ h₃ h₂ h₁ := by
    have hcs2 : (∑ h₃ : ZMod q, ∑ h₂ : ZMod q, A₂ h₃ h₂) ^ 2 ≤
        (q : ℝ) ^ 2 * ∑ h₃ : ZMod q, ∑ h₂ : ZMod q, (A₂ h₃ h₂) ^ 2 := by
      calc (∑ h₃ : ZMod q, ∑ h₂ : ZMod q, A₂ h₃ h₂) ^ 2
          ≤ (q : ℝ) * ∑ h₃ : ZMod q, (∑ h₂ : ZMod q, A₂ h₃ h₂) ^ 2 := by
            simpa [hcard_q] using sq_sum_le_card_mul_sum_sq_univ (fun h₃ => ∑ h₂, A₂ h₃ h₂)
        _ ≤ (q : ℝ) * ∑ h₃ : ZMod q, ((q : ℝ) * ∑ h₂ : ZMod q, (A₂ h₃ h₂) ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h₃ _ => by
              simpa [hcard_q] using sq_sum_le_card_mul_sum_sq_univ (fun h₂ => A₂ h₃ h₂)) hq_nn
        _ = (q : ℝ) ^ 2 * ∑ h₃ : ZMod q, ∑ h₂ : ZMod q, (A₂ h₃ h₂) ^ 2 := by
            rw [← Finset.mul_sum]; ring
    calc (∑ x : ZMod q, ∑ d : ZMod q,
          f x * g₁ (x + c₁ * d) * g₂ (x + c₂ * d) * g₃ (x + c₃ * d)) ^ 8
        = ((∑ x : ZMod q, ∑ d : ZMod q,
            f x * g₁ (x + c₁ * d) * g₂ (x + c₂ * d) * g₃ (x + c₃ * d)) ^ 4) ^ 2 := by ring
      _ ≤ ((q : ℝ) ^ 4 * ∑ h₃ : ZMod q, ∑ h₂ : ZMod q, A₂ h₃ h₂) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hstep2 2
      _ = (q : ℝ) ^ 8 * (∑ h₃ : ZMod q, ∑ h₂ : ZMod q, A₂ h₃ h₂) ^ 2 := by ring
      _ ≤ (q : ℝ) ^ 8 * ((q : ℝ) ^ 2 * ∑ h₃ : ZMod q, ∑ h₂ : ZMod q, (A₂ h₃ h₂) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs2 (by positivity)
      _ ≤ (q : ℝ) ^ 8 * ((q : ℝ) ^ 2 * ∑ h₃ : ZMod q, ∑ h₂ : ZMod q,
            (q : ℝ) ^ 2 * ∑ h₁ : ZMod q, A₃ h₃ h₂ h₁) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun h₃ _ => Finset.sum_le_sum fun h₂ _ => hA2_sq h₃ h₂)
              (by positivity)) (by positivity)
      _ = (q : ℝ) ^ 12 * ∑ h₃ : ZMod q, ∑ h₂ : ZMod q, ∑ h₁ : ZMod q, A₃ h₃ h₂ h₁ := by
          simp_rw [← Finset.mul_sum]; ring
  exact hstep3

theorem solution_aux :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R3.H1 := by
  classical
  intro p hp_fact E hfree
  dsimp only
  intro hα3p
  have hp_prime : p.Prime := hp_fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  let α : ℝ := (E.card : ℝ) / (p : ℝ)
  let ind : ZMod p → ℝ := fun x => if x ∈ E then (1 : ℝ) else 0
  let f : ZMod p → ℝ := fun x => ind x - α
  have hE_lt : E.card < p := by
    have hle : E.card ≤ p := by simpa [ZMod.card] using Finset.card_le_univ E
    refine lt_of_le_of_ne hle fun heq => ?_
    have huniv : E = Finset.univ := Finset.eq_univ_of_card E (by simpa [ZMod.card] using heq)
    exact hfree ⟨0, 1, one_ne_zero, fun i _ => by rw [huniv]; exact Finset.mem_univ _⟩
  have hp5 : 5 ≤ p := by
    by_contra hlt
    have hp_le4 : p ≤ 4 := by omega
    have hp23 : p = 2 ∨ p = 3 := by
      have := hp_prime.two_le
      rcases (show p = 2 ∨ p = 3 ∨ p = 4 by omega) with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hp_prime (by decide)
    rcases hp23 with rfl | rfl
    · have hE1 : (E.card : ℝ) ≤ 1 := by exact_mod_cast (show E.card ≤ 1 by omega)
      have hα_le : α ≤ 1 / 2 := by dsimp [α]; linarith
      have hα_nn : 0 ≤ α := by dsimp [α]; positivity
      have : α ^ 3 * 2 ≤ 1 / 4 := by nlinarith [sq_nonneg α]
      dsimp [α] at this
      linarith
    · have hE2 : (E.card : ℝ) ≤ 2 := by exact_mod_cast (show E.card ≤ 2 by omega)
      have hα_le : α ≤ 2 / 3 := by dsimp [α]; linarith
      have hα_nn : 0 ≤ α := by dsimp [α]; positivity
      have : α ^ 3 * 3 ≤ 8 / 9 := by nlinarith [sq_nonneg α]
      dsimp [α] at this
      linarith
  have hα_nn : 0 ≤ α := by dsimp [α]; positivity
  have hα_le1 : α ≤ 1 := by
    dsimp [α]
    rw [div_le_one hp_pos]
    exact_mod_cast hE_lt.le
  have hind_bd : ∀ u : ZMod p, |ind u| ≤ 1 := by
    intro u; dsimp [ind]; split_ifs <;> norm_num
  have hα_bd : ∀ _u : ZMod p, |α| ≤ 1 := fun _ => by rw [abs_of_nonneg hα_nn]; exact hα_le1
  have hcast_ne : ∀ m : ℕ, 1 ≤ m → m ≤ 3 → (m : ZMod p) ≠ 0 := by
    intro m hm1 hm3 h0
    have hdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp h0
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hcount_ind : ∑ x : ZMod p, ∑ d : ZMod p,
      ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d) = (E.card : ℝ) := by
    have hterm : ∀ x : ZMod p, ∑ d : ZMod p,
        ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d) = ind x := by
      intro x
      rw [Finset.sum_eq_single (0 : ZMod p)]
      · simp only [add_zero, mul_zero, ind]
        split_ifs <;> norm_num
      · intro d _ hd0
        by_contra hne
        have h0 : x ∈ E := by by_contra hx; simp [ind, hx] at hne
        have h1 : x + d ∈ E := by by_contra hx; simp [ind, hx] at hne
        have h2 : x + 2 * d ∈ E := by by_contra hx; simp [ind, hx] at hne
        have h3 : x + 3 * d ∈ E := by by_contra hx; simp [ind, hx] at hne
        refine hfree ⟨x, d, hd0, fun i hi => ?_⟩
        interval_cases i
        · simpa using h0
        · simpa using h1
        · simpa using h2
        · simpa using h3
      · intro h; exact absurd (Finset.mem_univ 0) h
    simp_rw [hterm, ind, Finset.sum_boole]
    simp
  have hcount_α : ∑ _x : ZMod p, ∑ _d : ZMod p, α * α * α * α = (p : ℝ) ^ 2 * α ^ 4 := by
    simp [ZMod.card]
    ring
  let T₀ := ∑ x : ZMod p, ∑ d : ZMod p, f x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d)
  let T₁ := ∑ x : ZMod p, ∑ d : ZMod p, α * f (x + d) * ind (x + 2 * d) * ind (x + 3 * d)
  let T₂ := ∑ x : ZMod p, ∑ d : ZMod p, α * α * f (x + 2 * d) * ind (x + 3 * d)
  let T₃ := ∑ x : ZMod p, ∑ d : ZMod p, α * α * α * f (x + 3 * d)
  have htele : (E.card : ℝ) - (p : ℝ) ^ 2 * α ^ 4 = T₀ + T₁ + T₂ + T₃ := by
    rw [← hcount_ind, ← hcount_α]
    dsimp only [T₀, T₁, T₂, T₃, f]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => by ring
  have hE_le_half : (E.card : ℝ) ≤ (p : ℝ) ^ 2 * α ^ 4 / 2 := by
    have hEq_card : (E.card : ℝ) = (p : ℝ) * α := by dsimp [α]; field_simp
    rw [hEq_card]
    have hmul : 2 * ((p : ℝ) * α) ≤ (α ^ 3 * (p : ℝ)) * ((p : ℝ) * α) :=
      mul_le_mul_of_nonneg_right hα3p (mul_nonneg hp_pos.le hα_nn)
    linarith
  have hdiff_ge : (p : ℝ) ^ 2 * α ^ 4 / 2 ≤ |T₀| + |T₁| + |T₂| + |T₃| := by
    have h1 : (p : ℝ) ^ 2 * α ^ 4 / 2 ≤ |(E.card : ℝ) - (p : ℝ) ^ 2 * α ^ 4| := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    rw [htele] at h1
    have htri : |T₀ + T₁ + T₂ + T₃| ≤ |T₀| + |T₁| + |T₂| + |T₃| := by
      calc |T₀ + T₁ + T₂ + T₃|
          ≤ |T₀ + T₁ + T₂| + |T₃| := abs_add_le _ _
        _ ≤ |T₀ + T₁| + |T₂| + |T₃| := by linarith [abs_add_le (T₀ + T₁) T₂]
        _ ≤ |T₀| + |T₁| + |T₂| + |T₃| := by linarith [abs_add_le T₀ T₁]
    exact h1.trans htri
  let U3 := ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ x : ZMod p,
    ((f x * f (x + h₁)) * (f (x + h₂) * f (x + h₂ + h₁))) *
    ((f (x + h₃) * f (x + h₃ + h₁)) * (f (x + h₃ + h₂) * f (x + h₃ + h₂ + h₁)))
  change (p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 ≤ U3
  have hfinish : ∀ T : ℝ, (p : ℝ) ^ 2 * (α ^ 4 / 8) ≤ |T| → T ^ 8 ≤ (p : ℝ) ^ 12 * U3 →
      (p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 ≤ U3 := by
    intro T hT hU
    have hpow : ((p : ℝ) ^ 2 * (α ^ 4 / 8)) ^ 8 ≤ T ^ 8 := by
      have h1 : ((p : ℝ) ^ 2 * (α ^ 4 / 8)) ^ 8 ≤ |T| ^ 8 :=
        pow_le_pow_left₀ (by positivity) hT 8
      have h2 : |T| ^ 8 = T ^ 8 := by
        rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, pow_mul, sq_abs]
      rwa [h2] at h1
    have hmul : (p : ℝ) ^ 12 * ((p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8) ≤ (p : ℝ) ^ 12 * U3 := by
      have hEqL : (p : ℝ) ^ 12 * ((p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8) =
          ((p : ℝ) ^ 2 * (α ^ 4 / 8)) ^ 8 := by ring
      rw [hEqL]
      exact hpow.trans hU
    exact le_of_mul_le_mul_left hmul (pow_pos hp_pos 12)
  have hshift : ∀ (s : ZMod p) (F₁ F₂ F₃ : ZMod p → ℝ) (a₁ a₂ a₃ : ZMod p),
      ∑ x : ZMod p, ∑ d : ZMod p,
        f (x + s * d) * F₁ (x + a₁ * d) * F₂ (x + a₂ * d) * F₃ (x + a₃ * d) =
      ∑ x : ZMod p, ∑ d : ZMod p,
        f x * F₁ (x + (a₁ - s) * d) * F₂ (x + (a₂ - s) * d) * F₃ (x + (a₃ - s) * d) := by
    intro s F₁ F₂ F₃ a₁ a₂ a₃
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    refine Fintype.sum_equiv (Equiv.addRight (s * d)) _ _ fun x => ?_
    change f (x + s * d) * F₁ (x + a₁ * d) * F₂ (x + a₂ * d) * F₃ (x + a₃ * d) =
      f (x + s * d) * F₁ (x + s * d + (a₁ - s) * d) * F₂ (x + s * d + (a₂ - s) * d) *
        F₃ (x + s * d + (a₃ - s) * d)
    have e1 : x + s * d + (a₁ - s) * d = x + a₁ * d := by ring
    have e2 : x + s * d + (a₂ - s) * d = x + a₂ * d := by ring
    have e3 : x + s * d + (a₃ - s) * d = x + a₃ * d := by ring
    rw [e1, e2, e3]
  have h1ne : (1 : ZMod p) ≠ 0 := by simpa using hcast_ne 1 (by omega) (by omega)
  have h2ne : (2 : ZMod p) ≠ 0 := by simpa using hcast_ne 2 (by omega) (by omega)
  have h3ne : (3 : ZMod p) ≠ 0 := by simpa using hcast_ne 3 (by omega) (by omega)
  have hmax : (p : ℝ) ^ 2 * (α ^ 4 / 8) ≤ |T₀| ∨ (p : ℝ) ^ 2 * (α ^ 4 / 8) ≤ |T₁| ∨
      (p : ℝ) ^ 2 * (α ^ 4 / 8) ≤ |T₂| ∨ (p : ℝ) ^ 2 * (α ^ 4 / 8) ≤ |T₃| := by
    by_contra hnot
    push Not at hnot
    linarith
  rcases hmax with h0 | h1 | h2 | h3
  · refine hfinish T₀ h0 ?_
    have hT0 : T₀ = ∑ x : ZMod p, ∑ d : ZMod p,
        f x * ind (x + 1 * d) * ind (x + 2 * d) * ind (x + 3 * d) := by
      dsimp only [T₀]; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => by ring_nf
    rw [hT0]
    exact von_neumann_U3 f ind ind ind 1 2 3 h1ne h2ne h3ne hind_bd hind_bd hind_bd
  · refine hfinish T₁ h1 ?_
    have hT1 : T₁ = ∑ x : ZMod p, ∑ d : ZMod p,
        f x * (fun _ => α) (x + ((0 : ZMod p) - 1) * d) *
          ind (x + ((2 : ZMod p) - 1) * d) * ind (x + ((3 : ZMod p) - 1) * d) := by
      rw [← hshift 1 (fun _ => α) ind ind 0 2 3]
      dsimp only [T₁]; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => by ring_nf
    rw [hT1]
    exact von_neumann_U3 f (fun _ => α) ind ind (0 - 1) (2 - 1) (3 - 1)
      (by simpa using neg_ne_zero.mpr h1ne)
      (by simpa [show (2 : ZMod p) - 1 = 1 by ring] using h1ne)
      (by simpa [show (3 : ZMod p) - 1 = 2 by ring] using h2ne)
      hα_bd hind_bd hind_bd
  · refine hfinish T₂ h2 ?_
    have hT2 : T₂ = ∑ x : ZMod p, ∑ d : ZMod p,
        f x * (fun _ => α) (x + ((0 : ZMod p) - 2) * d) *
          (fun _ => α) (x + ((1 : ZMod p) - 2) * d) * ind (x + ((3 : ZMod p) - 2) * d) := by
      rw [← hshift 2 (fun _ => α) (fun _ => α) ind 0 1 3]
      dsimp only [T₂]; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => by ring_nf
    rw [hT2]
    exact von_neumann_U3 f (fun _ => α) (fun _ => α) ind (0 - 2) (1 - 2) (3 - 2)
      (by simpa using neg_ne_zero.mpr h2ne)
      (by simpa [show (1 : ZMod p) - 2 = -1 by ring] using neg_ne_zero.mpr h1ne)
      (by simpa [show (3 : ZMod p) - 2 = 1 by ring] using h1ne)
      hα_bd hα_bd hind_bd
  · refine hfinish T₃ h3 ?_
    have hT3 : T₃ = ∑ x : ZMod p, ∑ d : ZMod p,
        f x * (fun _ => α) (x + ((0 : ZMod p) - 3) * d) *
          (fun _ => α) (x + ((1 : ZMod p) - 3) * d) * (fun _ => α) (x + ((2 : ZMod p) - 3) * d) := by
      rw [← hshift 3 (fun _ => α) (fun _ => α) (fun _ => α) 0 1 2]
      dsimp only [T₃]; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => by ring_nf
    rw [hT3]
    exact von_neumann_U3 f (fun _ => α) (fun _ => α) (fun _ => α) (0 - 3) (1 - 3) (2 - 3)
      (by simpa using neg_ne_zero.mpr h3ne)
      (by simpa [show (1 : ZMod p) - 3 = -2 by ring] using neg_ne_zero.mpr h2ne)
      (by simpa [show (2 : ZMod p) - 3 = -1 by ring] using neg_ne_zero.mpr h1ne)
      hα_bd hα_bd hα_bd

end OMA.Proof_Erdos142_Up95052_H1

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R3.H1 :=
  OMA.Proof_Erdos142_Up95052_H1.solution_aux
