import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H1_R3

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R3.H1.R1.H1.R3.H2

Given an eventual bound `(r k N : ℝ) ≤ C * N * exp (-c * log N ^ ε)` for `N ≥ N₀`,
setting `C' = max C (exp (c * log (max 2 N₀) ^ ε))` handles all `N ≥ N₀` directly and
all `2 ≤ N < N₀` via `r k N ≤ N` and monotonicity of `log N ^ ε`.
-/

namespace OMA.Proof_Erdos142_Up92238_H2

open Erdos142 Filter Real

private lemma r_le_self (k N : ℕ) : r k N ≤ N := by
  unfold Erdos142.r
  refine csSup_le' ?_
  rintro _ ⟨S, hS, -, rfl⟩
  exact (Finset.card_le_card hS).trans_eq (by simp [Nat.card_Icc])

theorem solution_aux :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H1_R3.H2 := by
  intro k C c ε hC hc hε hev
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  let M : ℕ := max 2 N₀
  let C' : ℝ := max C (Real.exp (c * Real.log (M : ℝ) ^ ε))
  have hC'_pos : 0 < C' := lt_of_lt_of_le hC (le_max_left _ _)
  refine ⟨C', hC'_pos, fun N hN2 => ?_⟩
  by_cases hge : N₀ ≤ N
  · have h1 := hN₀ N hge
    have hCC' : C ≤ C' := le_max_left _ _
    have hnn : 0 ≤ (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε) := by positivity
    calc (r k N : ℝ)
        ≤ C * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε) := h1
      _ = C * ((N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε)) := by ring
      _ ≤ C' * ((N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε)) :=
          mul_le_mul_of_nonneg_right hCC' hnn
      _ = C' * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε) := by ring
  · have hNM : N ≤ M := by dsimp [M]; omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have hlog_le : Real.log (N : ℝ) ≤ Real.log (M : ℝ) :=
      Real.log_le_log hN_pos (by exact_mod_cast hNM)
    have hrpow : Real.log (N : ℝ) ^ ε ≤ Real.log (M : ℝ) ^ ε :=
      Real.rpow_le_rpow hlog_nn hlog_le hε.le
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp (c * Real.log (M : ℝ) ^ ε) * Real.exp (-c * Real.log (N : ℝ) ^ ε) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have := mul_le_mul_of_nonneg_left hrpow hc.le
      linarith
    have hC'_ge : Real.exp (c * Real.log (M : ℝ) ^ ε) ≤ C' := le_max_right _ _
    have hrN : (r k N : ℝ) ≤ (N : ℝ) := by exact_mod_cast r_le_self k N
    calc (r k N : ℝ)
        ≤ (N : ℝ) := hrN
      _ = 1 * (N : ℝ) := (one_mul _).symm
      _ ≤ (Real.exp (c * Real.log (M : ℝ) ^ ε) * Real.exp (-c * Real.log (N : ℝ) ^ ε)) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hexp_ge1 hN_pos.le
      _ ≤ (C' * Real.exp (-c * Real.log (N : ℝ) ^ ε)) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC'_ge (Real.exp_pos _).le) hN_pos.le
      _ = C' * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε) := by ring

end OMA.Proof_Erdos142_Up92238_H2

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H1_R3.H2 :=
  OMA.Proof_Erdos142_Up92238_H2.solution_aux
