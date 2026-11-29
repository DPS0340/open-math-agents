import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2_H2_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H1.R2.H2.R1.H2.R1.H2

Credit: @DPS0340
-/

namespace W43P_Erdos142_variantslowerR1H2R1H1R2H1R2H2R1H2R1H2

open scoped BigOperators

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2_H2_R1_H2_R1.H2 := by
  classical
  intro q hq f ξ η hf hη hsum
  let g : ZMod q × ZMod q → ℝ := fun p =>
    ‖∑ x : ZMod q, ((f x * f (x + p.1) * f (x + p.2) * f (x + p.1 + p.2) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((x * ξ p.1 p.2).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2
  have hg_le : ∀ p : ZMod q × ZMod q, g p ≤ (q : ℝ) ^ 2 := by
    intro p
    dsimp only [g]
    have hnorm : ‖∑ x : ZMod q, ((f x * f (x + p.1) * f (x + p.2) * f (x + p.1 + p.2) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ p.1 p.2).val : ℕ) : ℂ) / (q : ℂ))‖ ≤ (q : ℝ) := by
      calc ‖∑ x : ZMod q, ((f x * f (x + p.1) * f (x + p.2) * f (x + p.1 + p.2) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ p.1 p.2).val : ℕ) : ℂ) / (q : ℂ))‖
          ≤ ∑ x : ZMod q, ‖((f x * f (x + p.1) * f (x + p.2) * f (x + p.1 + p.2) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ p.1 p.2).val : ℕ) : ℂ) / (q : ℂ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _x : ZMod q, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
            rw [norm_mul, Complex.norm_real]
            have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * (((x * ξ p.1 p.2).val : ℕ) : ℂ) / (q : ℂ))‖ = 1 := by
              have harg : (2 * Real.pi * Complex.I * (((x * ξ p.1 p.2).val : ℕ) : ℂ) / (q : ℂ)) =
                  (((2 * Real.pi * (((x * ξ p.1 p.2).val : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I := by
                push_cast; ring
              rw [harg, Complex.norm_exp_ofReal_mul_I]
            rw [hexp, mul_one, Real.norm_eq_abs]
            have h12 : |f x * f (x + p.1)| ≤ 1 := by
              rw [abs_mul]; exact mul_le_one₀ (hf x) (abs_nonneg _) (hf (x + p.1))
            have h123 : |f x * f (x + p.1) * f (x + p.2)| ≤ 1 := by
              rw [abs_mul]; exact mul_le_one₀ h12 (abs_nonneg _) (hf (x + p.2))
            rw [abs_mul]; exact mul_le_one₀ h123 (abs_nonneg _) (hf (x + p.1 + p.2))
        _ = (q : ℝ) := by simp [ZMod.card q]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  let H : Finset (ZMod q × ZMod q) := Finset.univ.filter (fun p => (q : ℝ) ^ 2 * η / 2 ≤ g p)
  refine ⟨H, ?_, fun p hp => (Finset.mem_filter.mp hp).2⟩
  have hsum_prod : (q : ℝ) ^ 4 * η ≤ ∑ p : ZMod q × ZMod q, g p := by
    rw [Fintype.sum_prod_type]
    exact hsum
  have hsplit : ∑ p : ZMod q × ZMod q, g p =
      (∑ p ∈ H, g p) + ∑ p ∈ Finset.univ.filter (fun p => ¬ ((q : ℝ) ^ 2 * η / 2 ≤ g p)), g p :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => (q : ℝ) ^ 2 * η / 2 ≤ g p) g).symm
  have hH_le : ∑ p ∈ H, g p ≤ (H.card : ℝ) * (q : ℝ) ^ 2 := by
    calc ∑ p ∈ H, g p ≤ ∑ _p ∈ H, (q : ℝ) ^ 2 := Finset.sum_le_sum fun p _ => hg_le p
      _ = (H.card : ℝ) * (q : ℝ) ^ 2 := by simp
  have hHc_le : ∑ p ∈ Finset.univ.filter (fun p => ¬ ((q : ℝ) ^ 2 * η / 2 ≤ g p)), g p ≤ (q : ℝ) ^ 4 * η / 2 := by
    have h1 : ∑ p ∈ Finset.univ.filter (fun p => ¬ ((q : ℝ) ^ 2 * η / 2 ≤ g p)), g p ≤
        ∑ _p ∈ Finset.univ.filter (fun p => ¬ ((q : ℝ) ^ 2 * η / 2 ≤ g p)), ((q : ℝ) ^ 2 * η / 2) :=
      Finset.sum_le_sum fun p hp => le_of_not_ge (Finset.mem_filter.mp hp).2
    have hcard_le : ((Finset.univ.filter (fun p : ZMod q × ZMod q => ¬ ((q : ℝ) ^ 2 * η / 2 ≤ g p))).card : ℝ) ≤ (q : ℝ) ^ 2 := by
      have hc : (Finset.univ.filter (fun p : ZMod q × ZMod q => ¬ ((q : ℝ) ^ 2 * η / 2 ≤ g p))).card ≤
          (Finset.univ : Finset (ZMod q × ZMod q)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have hc' : ((Finset.univ.filter (fun p : ZMod q × ZMod q => ¬ ((q : ℝ) ^ 2 * η / 2 ≤ g p))).card : ℝ) ≤
          ((Finset.univ : Finset (ZMod q × ZMod q)).card : ℝ) :=
        Nat.cast_le.mpr hc
      simpa [Finset.card_univ, Fintype.card_prod, ZMod.card q, sq] using hc'
    have hnonneg : 0 ≤ (q : ℝ) ^ 2 * η / 2 := by positivity
    calc ∑ p ∈ Finset.univ.filter (fun p => ¬ ((q : ℝ) ^ 2 * η / 2 ≤ g p)), g p
        ≤ ((Finset.univ.filter (fun p => ¬ ((q : ℝ) ^ 2 * η / 2 ≤ g p))).card : ℝ) * ((q : ℝ) ^ 2 * η / 2) := by
          simpa using h1
      _ ≤ (q : ℝ) ^ 2 * ((q : ℝ) ^ 2 * η / 2) := mul_le_mul_of_nonneg_right hcard_le hnonneg
      _ = (q : ℝ) ^ 4 * η / 2 := by ring
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq.out)
  have hq2_pos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
  have hmul : (q : ℝ) ^ 2 * ((q : ℝ) ^ 2 * η / 2) ≤ (q : ℝ) ^ 2 * (H.card : ℝ) := by linarith
  exact le_of_mul_le_mul_left hmul hq2_pos

end W43P_Erdos142_variantslowerR1H2R1H1R2H1R2H2R1H2R1H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2_H2_R1_H2_R1.H2 :=
  W43P_Erdos142_variantslowerR1H2R1H1R2H1R2H2R1H2R1H2.sol
