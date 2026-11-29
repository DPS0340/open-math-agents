import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3_H1_R2

open Finset
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3_H1_R2.H1 := by
  intro k p _ hk F
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [Fintype.expect_eq_sum_div_card]
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [← Finset.sum_div, div_div]
  congr 1
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  push_cast
  rw [← pow_succ]
  congr 1
  omega
