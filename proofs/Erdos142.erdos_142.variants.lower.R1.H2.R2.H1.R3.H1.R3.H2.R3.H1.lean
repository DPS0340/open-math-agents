import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H1_R3_H2_R3

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H1_R3_H2_R3.H1 := by
  intro p _ ξ
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [Fintype.expect_eq_sum_div_card]
  have hcard : (Fintype.card (ZMod p × ZMod p × ZMod p × ZMod p) : ℝ) = (p : ℝ) ^ 4 := by
    simp [Fintype.card_prod, ZMod.card]
    ring
  rw [hcard, Finset.sum_boole]
