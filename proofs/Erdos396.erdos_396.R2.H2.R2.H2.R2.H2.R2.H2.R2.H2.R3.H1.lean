import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R2.H2.R3.H1

Credit: @DPS0340
-/

namespace W78P_Erdos396_R2H2R2H2R2H2R2H2R2H2R3H1

theorem sol : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3.H1 := by
  intro T C G hGT hCG
  refine ⟨Finset.range T \ G, Finset.sdiff_subset, ?_, fun t ht hnot => ?_⟩
  · have hsum : (Finset.range T \ G).card + G.card = T := by
      rw [Finset.card_sdiff_add_card_eq_card hGT, Finset.card_range]
    omega
  · by_contra hnt
    exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr ht, hnt⟩)

end W78P_Erdos396_R2H2R2H2R2H2R2H2R2H2R3H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3.H1 :=
  W78P_Erdos396_R2H2R2H2R2H2R2H2R2H2R3H1.sol
