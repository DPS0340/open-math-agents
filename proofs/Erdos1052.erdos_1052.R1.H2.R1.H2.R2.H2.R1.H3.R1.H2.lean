import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R1_H3_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2

Credit: @DPS0340
-/

namespace W44P_Erdos1052_R1H2R1H2R2H2R1H3R1H2

open scoped BigOperators

theorem sol : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R1_H3_R1.H2 := by
  intro N₁
  refine ⟨N₁, ?_⟩
  intro n hlt
  intros
  have hpf_le : n.primeFactors.card ≤ n := by
    have hsub : n.primeFactors ⊆ Finset.Icc 1 n := by
      intro p hp
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_le,
        Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2) (Nat.dvd_of_mem_primeFactors hp)⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  refine le_trans ?_ (le_of_lt hlt)
  refine le_trans ?_ hpf_le
  apply Finset.card_le_card
  intro p hp
  exact Finset.erase_subset 2 n.primeFactors (Finset.sdiff_subset (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)

end W44P_Erdos1052_R1H2R1H2R2H2R1H3R1H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R1_H3_R1.H2 :=
  W44P_Erdos1052_R1H2R1H2R2H2R1H3R1H2.sol
