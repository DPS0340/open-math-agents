import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R1.H1.R1.H1.R1.H2

Credit: @DPS0340
-/

namespace W60P_Erdos142_variantslowerR1H2R3H1R1H1R2H2R1H1R1H1R1H2

open scoped BigOperators

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1.H2 := by
  classical
  intro q hq f ξ η hf hη hsum
  let g : ZMod q → ℝ := fun h =>
    ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2
  have hg_le : ∀ h : ZMod q, g h ≤ (q : ℝ) ^ 2 := by
    intro h
    dsimp only [g]
    have hnorm : ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ≤ (q : ℝ) := by
      calc ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖
          ≤ ∑ x : ZMod q, ‖((f x * f (x + h) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _x : ZMod q, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
            rw [norm_mul, Complex.norm_real]
            have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ = 1 := by
              have harg : (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ)) =
                  (((2 * Real.pi * (((x * ξ h).val : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I := by
                push_cast; ring
              rw [harg, Complex.norm_exp_ofReal_mul_I]
            rw [hexp, mul_one, Real.norm_eq_abs, abs_mul]
            have h1 := hf x
            have h2 := hf (x + h)
            have h10 : 0 ≤ |f x| := abs_nonneg _
            have h20 : 0 ≤ |f (x + h)| := abs_nonneg _
            nlinarith
        _ = (q : ℝ) := by simp [ZMod.card q]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  let H : Finset (ZMod q) := Finset.univ.filter (fun h => (q : ℝ) ^ 2 * η / 2 ≤ g h)
  refine ⟨H, ?_, fun h hh => (Finset.mem_filter.mp hh).2⟩
  have hsplit : ∑ h : ZMod q, g h = (∑ h ∈ H, g h) + ∑ h ∈ Finset.univ.filter (fun h => ¬ ((q : ℝ) ^ 2 * η / 2 ≤ g h)), g h :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun h => (q : ℝ) ^ 2 * η / 2 ≤ g h) g).symm
  have hH_le : ∑ h ∈ H, g h ≤ (H.card : ℝ) * (q : ℝ) ^ 2 := by
    calc ∑ h ∈ H, g h ≤ ∑ _h ∈ H, (q : ℝ) ^ 2 := Finset.sum_le_sum fun h _ => hg_le h
      _ = (H.card : ℝ) * (q : ℝ) ^ 2 := by simp
  have hHc_le : ∑ h ∈ Finset.univ.filter (fun h => ¬ ((q : ℝ) ^ 2 * η / 2 ≤ g h)), g h ≤ (q : ℝ) ^ 3 * η / 2 := by
    have h1 : ∑ h ∈ Finset.univ.filter (fun h => ¬ ((q : ℝ) ^ 2 * η / 2 ≤ g h)), g h ≤
        ∑ _h ∈ Finset.univ.filter (fun h => ¬ ((q : ℝ) ^ 2 * η / 2 ≤ g h)), ((q : ℝ) ^ 2 * η / 2) :=
      Finset.sum_le_sum fun h hh => le_of_not_ge (Finset.mem_filter.mp hh).2
    have hcard_le : ((Finset.univ.filter (fun h : ZMod q => ¬ ((q : ℝ) ^ 2 * η / 2 ≤ g h))).card : ℝ) ≤ (q : ℝ) := by
      have hc : (Finset.univ.filter (fun h : ZMod q => ¬ ((q : ℝ) ^ 2 * η / 2 ≤ g h))).card ≤ (Finset.univ : Finset (ZMod q)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have hc' : ((Finset.univ.filter (fun h : ZMod q => ¬ ((q : ℝ) ^ 2 * η / 2 ≤ g h))).card : ℝ) ≤ ((Finset.univ : Finset (ZMod q)).card : ℝ) :=
        Nat.cast_le.mpr hc
      simpa [Finset.card_univ, ZMod.card q] using hc'
    have hnonneg : 0 ≤ (q : ℝ) ^ 2 * η / 2 := by positivity
    calc ∑ h ∈ Finset.univ.filter (fun h => ¬ ((q : ℝ) ^ 2 * η / 2 ≤ g h)), g h
        ≤ ((Finset.univ.filter (fun h => ¬ ((q : ℝ) ^ 2 * η / 2 ≤ g h))).card : ℝ) * ((q : ℝ) ^ 2 * η / 2) := by
          simpa using h1
      _ ≤ (q : ℝ) * ((q : ℝ) ^ 2 * η / 2) := mul_le_mul_of_nonneg_right hcard_le hnonneg
      _ = (q : ℝ) ^ 3 * η / 2 := by ring
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq.out)
  have hq2_pos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
  have hineq : (q : ℝ) ^ 3 * η ≤ (H.card : ℝ) * (q : ℝ) ^ 2 + (q : ℝ) ^ 3 * η / 2 := by
    change (q : ℝ) ^ 3 * η ≤ ∑ h : ZMod q, g h at hsum
    linarith
  have hmul : (q : ℝ) ^ 2 * ((q : ℝ) * η / 2) ≤ (q : ℝ) ^ 2 * (H.card : ℝ) := by linarith
  exact le_of_mul_le_mul_left hmul hq2_pos

end W60P_Erdos142_variantslowerR1H2R3H1R1H1R2H2R1H1R1H1R1H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1.H2 :=
  W60P_Erdos142_variantslowerR1H2R3H1R1H1R2H2R1H1R1H1R1H2.sol
