import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @DPS0340

namespace OMA.Proof_Erdos142_Up78271_H1

open Finset
open scoped BigOperators Classical

private lemma prod_sub_one_eq_sum_nonempty {k : ℕ} (a : Fin k → ℂ) :
    (∏ j : Fin k, a j) - 1 =
      ∑ U ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅, ∏ j ∈ U, (a j - 1) := by
  have hrew : ∏ j : Fin k, a j = ∏ j ∈ (Finset.univ : Finset (Fin k)), ((a j - 1) + 1) :=
    Finset.prod_congr rfl fun j _ => by ring
  rw [hrew, Finset.prod_add]
  have h1 : ∀ U ∈ (Finset.univ : Finset (Fin k)).powerset,
      (∏ j ∈ U, (a j - 1)) * (∏ _j ∈ Finset.univ \ U, (1 : ℂ)) = ∏ j ∈ U, (a j - 1) := by
    intro U _; simp
  rw [Finset.sum_congr rfl h1]
  have hmem : (∅ : Finset (Fin k)) ∈ (Finset.univ : Finset (Fin k)).powerset :=
    Finset.empty_mem_powerset _
  rw [← Finset.add_sum_erase _ _ hmem]
  simp

theorem solution_aux :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro k N _ μ χ ε hε hlt
  let S : Finset (Finset (Fin k)) := (Finset.univ : Finset (Fin k)).powerset.erase ∅
  let g : (ZMod N × ZMod N) → Fin k → ℂ := fun z j =>
    ((μ (z.1 + (j.val : ZMod N) * z.2).val : ℝ) : ℂ)
  have hexp :
      (𝔼 z : ZMod N × ZMod N, χ z * ((∏ j : Fin k, g z j) - 1)) =
      ∑ U ∈ S, 𝔼 z : ZMod N × ZMod N, χ z * (∏ j ∈ U, (g z j - 1)) := by
    have hpt : ∀ z : ZMod N × ZMod N,
        χ z * ((∏ j : Fin k, g z j) - 1) =
        ∑ U ∈ S, χ z * (∏ j ∈ U, (g z j - 1)) := by
      intro z
      rw [prod_sub_one_eq_sum_nonempty (g z), Finset.mul_sum]
    simp_rw [hpt]
    simp only [expect_eq_sum_div_card, Finset.sum_div]
    rw [Finset.sum_comm]
  have htri : ‖𝔼 z : ZMod N × ZMod N, χ z * ((∏ j : Fin k, g z j) - 1)‖ ≤
      ∑ U ∈ S, ‖𝔼 z : ZMod N × ZMod N, χ z * (∏ j ∈ U, (g z j - 1))‖ := by
    rw [hexp]
    exact norm_sum_le S _
  by_contra hall
  push Not at hall
  have hsum_le : ∑ U ∈ S, ‖𝔼 z : ZMod N × ZMod N, χ z * (∏ j ∈ U, (g z j - 1))‖ ≤
      (S.card : ℝ) * (ε / (2 : ℝ) ^ k) := by
    calc ∑ U ∈ S, ‖𝔼 z : ZMod N × ZMod N, χ z * (∏ j ∈ U, (g z j - 1))‖
        ≤ ∑ _U ∈ S, (ε / (2 : ℝ) ^ k) := by
          apply Finset.sum_le_sum; intro U hU
          have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hU).1
          exact hall U hUne
      _ = (S.card : ℝ) * (ε / (2 : ℝ) ^ k) := by simp
  have hcard : (S.card : ℝ) ≤ (2 : ℝ) ^ k := by
    have hnat : S.card ≤ 2 ^ k := by
      dsimp only [S]
      have h1 := Finset.card_erase_le (s := (Finset.univ : Finset (Fin k)).powerset) (a := ∅)
      simpa [Finset.card_powerset, Fintype.card_fin] using h1
    exact_mod_cast hnat
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hle_eps : (S.card : ℝ) * (ε / (2 : ℝ) ^ k) ≤ ε := by
    calc (S.card : ℝ) * (ε / (2 : ℝ) ^ k)
        ≤ (2 : ℝ) ^ k * (ε / (2 : ℝ) ^ k) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ε := mul_div_cancel₀ ε h2k_pos.ne'
  linarith

end OMA.Proof_Erdos142_Up78271_H1

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 :=
  OMA.Proof_Erdos142_Up78271_H1.solution_aux
